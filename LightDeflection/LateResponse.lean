import LightDeflection.ForceWindow
import LightDeflection.TailWings
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (j : CubicSite) (s : ℝ) (n : ℕ) (l : ℤ) (r : ℝ)

def recentSignal :=
  ∑ i ∈ wings j n l r, inwardAxis j i * (2*overlapCost (commonWave j s)
    (laterWave j s ((l:ℝ) - depth j + r)) n i)

theorem lateOnly :
    wingSignal j s n l r = recentSignal j s n l r ∧
    wingPower j n l r (forceWave j s) =
    wingPower j n l r (laterWave j s ((l:ℝ) - depth j + r)) := by
  have g (i) (h : i ∈ wings j n l r) :
      (l:ℝ) - depth j + r ≤ ahead j i + |inwardAxis j i| := by
    obtain ⟨a,b⟩ := Finset.mem_filter.mp h
    exact add_le_add (sub_le_sub (Int.cast_le.mpr (Finset.mem_filter.mp a).2.1) le_rfl) b
  constructor
  · apply Finset.sum_congr rfl
    intro i hi
    rw [(windowCost j s _ (g i hi) n).2]
  · exact Finset.sum_congr rfl fun i hi => (windowCost j s _ (g i hi) n).1

theorem wingReverse (hr : 0 ≤ r) :
    wingSignal j s n l r ≤
      r * stripEnergy j s n l (tipCut j n) + trailMoment j s n l (inwardAxis j) := by
  rw [sideForces,costForces,wingSignal,wings,Finset.sum_filter,beltCost,beltCost,
    ← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  split
  · exact le_add_of_nonneg_left (mul_nonneg hr (add_nonneg (wavePositive ..) (wavePositive ..)))
  · next h =>
      have a := overlapBound (commonWave j s) (forceWave j s) n i 1
      rw [one_mul,one_pow,one_mul] at a
      rw [← neg_le_iff_add_nonneg]
      apply le_trans (neg_le_abs _)
      rw [abs_mul]
      exact mul_le_mul (le_of_not_ge h) a (abs_nonneg _) hr

theorem trailCap :
    trailMoment j s n l (ahead j) ≤ 2*((n:ℝ)+5)*stripEnergy j s n l (tipCut j n) := by
  rw [trailMoment,stripEnergy,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h := (Finset.mem_filter.mp hi).2.2
  unfold tipCut at h
  apply mul_le_mul_of_nonneg_right _ (Carrier.positive ..)
  unfold ahead
  exact_mod_cast (show depth i - depth j ≤ 2*((n:ℤ)+5) by omega)

theorem powerNeed (lo : depth j < l) (c : ℝ) (hc : 0 < c)
    (h : 2*(c*((n:ℝ)+5))*stripEnergy j s n l (tipCut j n) ≤
      recentSignal j s n l (c*((n:ℝ)+5))) :
    (c/2)^2 * stripEnergy j s n l (tipCut j n) ≤
      wingPower j n l (c*((n:ℝ)+5))
        (laterWave j s ((l:ℝ) - depth j + c*((n:ℝ)+5))) := by
  let R := c*((n:ℝ)+5)
  obtain ⟨q,p⟩ := lateOnly j s n l R
  rw [← p]
  have b := wingUpper j s n l R lo (2/c) (by positivity)
  rw [q] at b
  have z := (mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 2/c by positivity)).trans b
  dsimp only [R] at *
  field_simp at z
  linarith only [z]

end LightDeflection.Dynamic.Flyby.Modes
