import LightDeflection.MatchGuard
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

/-- A lower count using the χ spring and a debit for moving axes. -/
def reliableSteps (n m : ℕ) (b : ℝ) :=
  (Finset.Ico m (76*n)).filter (fun k =>
    radius0*b + ‖axisCorrection n (2*m) k‖ ≤ ‖springAt n (2*m) k‖)

def reliableFraction (n m : ℕ) (b : ℝ) :=
  pitchStep n * ((reliableSteps n m b).card:ℝ)

theorem certifiedKicks (n m : ℕ) (hm : 0 < m) (r : m ≤ 2*n) (b : ℝ) :
    reliableSteps n m b ⊆ active (testShot 76 n) m (76*n) b := by
  intro k hk
  obtain ⟨u,v⟩ := Finset.mem_filter.mp hk
  obtain ⟨l,h⟩ := Finset.mem_Ico.mp u
  have e := stepSize n m k hm r l h
  have d := norm_sub_le (springAt n (2*m) k + axisCorrection n (2*m) k) (axisCorrection n (2*m) k)
  rw [add_sub_cancel_right] at d
  apply Finset.mem_filter.mpr
  refine ⟨u,(mul_le_mul_iff_right₀ reference_data.1).mp ?_⟩
  linarith only [d,e,v]

theorem certifiedFraction (n m : ℕ) (hm : 0 < m) (r : m ≤ 2*n) (b : ℝ) :
    reliableFraction n m b ≤ activeFraction n m b := by
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card (certifiedKicks n m hm r b))
    (by unfold pitchStep PulseSpeed.mesh; positivity)

theorem sustainedFromSpring (m : ℕ → ℕ) (r : ∀ n, n ≤ m n ∧ m n ≤ 2*n)
    {b c : ℝ} (hb : 0 < b) (h : ∀ᶠ n in atTop, c ≤ reliableFraction n (m n) b)
    {η : ℝ} (small : η < c*b^2/32) :
    ∀ᶠ n in atTop, η ≤ afterAt 76 n (m n) := by
  apply improvedMinimum m r hb _ small
  filter_upwards [eventually_gt_atTop (0:ℕ),h] with n hn hn'
  exact hn'.trans (certifiedFraction n (m n) (hn.trans_le (r n).1) (r n).2 b)

end LightDeflection.Receiver
