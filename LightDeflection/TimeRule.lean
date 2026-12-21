import LightDeflection.TimeMesh
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def stableTicks :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ r ≥ N, meshCost n r < ε

theorem shiftLimit (s : stableTicks) :
    ∃ d : ℝ, Tendsto lateShift atTop (𝓝 d) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε he
  obtain ⟨N,h⟩ := s ε he
  refine ⟨N+1,fun n hn r hr => ?_⟩
  rw [Real.dist_eq]
  exact (meshBound n r (by omega) (by omega)).trans_lt (h n (by omega) r (by omega))

def adverse (n : ℕ) :=
  pitchStep n * ∑ j ∈ Finset.range (76*n), max 0 (-tickDiff n j)

def mismatch (n : ℕ) :=
  pitchStep n * ∑ j ∈ Finset.range (76*n), tickError n j

theorem ordering (n : ℕ) (hn : 0 < n) :
    -lateShift n ≤ adverse n ∧ adverse n ≤ mismatch n := by
  have u : 0 ≤ pitchStep n := by unfold pitchStep PulseSpeed.mesh; positivity
  unfold adverse mismatch lateShift
  rw [tickDifference n hn,← mul_neg,← Finset.sum_neg_distrib]
  constructor
  · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => le_max_right _ _) u
  · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
      (max_le (abs_nonneg _) (neg_le_abs _)).trans (oneError n j hn)) u

def orderedTicks := ∃ b : ℝ, b < firstGap ∧ ∀ᶠ n in atTop, adverse n ≤ b

theorem repeatable (s : stableTicks) (o : orderedTicks) :
    (∀ᶠ n in atTop, 0 < legTime 76 n) ∧
      ∃ v : ℝ, 0 < v ∧ Tendsto (rawSpeed 76) atTop (𝓝 v) := by
  obtain ⟨b,hb,h⟩ := o
  obtain ⟨d,hd⟩ := shiftLimit s
  have l : -b ≤ d := by
    apply ge_of_tendsto hd
    filter_upwards [eventually_gt_atTop (0:ℕ),h] with n hn u
    linarith only [u,(ordering n hn).1]
  obtain ⟨_,p,v,w⟩ := positiveLimit 76 hd (by linarith only [l,hb])
  exact ⟨p,_,w,v⟩

end LightDeflection.Receiver
