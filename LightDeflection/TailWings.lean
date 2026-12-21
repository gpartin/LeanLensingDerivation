import LightDeflection.TailForces
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (j : CubicSite) (s : ℝ) (n : ℕ) (l : ℤ) (r : ℝ)
def wings := (belt j n l).filter (fun i => r ≤ |inwardAxis j i|)
def wingSignal :=
  ∑ i ∈ wings j n l r, inwardAxis j i * (2*overlapCost (commonWave j s) (forceWave j s) n i)
def wingPower (f : Field) := ∑ i ∈ wings j n l r, waveCost f n i

theorem tailDepth :
    ((l:ℝ) - depth j) * stripEnergy j s n l (tipCut j n) ≤ trailMoment j s n l (ahead j) := by
  rw [stripEnergy,trailMoment,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_right (sub_le_sub (Int.cast_le.mpr (Finset.mem_filter.mp hi).2.1) le_rfl) (Carrier.positive ..)

theorem beltWidth {i : CubicSite} (h : i ∈ belt j n l) (lo : depth j < l) :
    |inwardAxis j i| ≤ 2*((n:ℝ)+5) := by
  obtain ⟨hi,u,_⟩ := Finset.mem_filter.mp h
  have col (x : CubicSite) (hx : x ∈ reach (tandem j) (n+5)) (v : l ≤ depth x) :
      |arm (lateral j) x| ≤ 2*((n:ℝ)+5) := by
    have := narrow j hx
    unfold arm
    exact_mod_cast (show |lateral x - lateral j| ≤ 2*((n:ℤ)+5) by omega)
  rw [inwardAxis,abs_neg]
  rcases Finset.mem_union.mp hi with hx|hx
  · exact col i hx u
  · obtain ⟨x,hx',rfl⟩ := Finset.mem_image.mp hx
    rw [mirrorArm,abs_neg]
    rw [sameDepth] at u
    exact col x hx' u

theorem wingLower (hr : 0 ≤ r) :
    trailMoment j s n l (inwardAxis j) ≤
      r * stripEnergy j s n l (tipCut j n) + wingSignal j s n l r := by
  rw [sideForces,costForces,wingSignal,wings,Finset.sum_filter,beltCost,beltCost,
    ← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  split
  · exact le_add_of_nonneg_left (mul_nonneg hr (add_nonneg (wavePositive ..) (wavePositive ..)))
  · next h =>
      rw [add_zero]
      have a := overlapBound (commonWave j s) (forceWave j s) n i 1
      rw [one_mul,one_pow,one_mul] at a
      exact (le_abs_self _).trans ((abs_mul _ _).le.trans
        (mul_le_mul (le_of_not_ge h) a (abs_nonneg _) hr))

theorem wingUpper (lo : depth j < l) (a : ℝ) (ha : 0 < a) :
    a * wingSignal j s n l r ≤
      2*((n:ℝ)+5)*(stripEnergy j s n l (tipCut j n) + a^2 * wingPower j n l r (forceWave j s)) := by
  have sub : wingPower j n l r (commonWave j s) ≤ stripEnergy j s n l (tipCut j n) := by
    rw [costForces]
    apply le_add_of_le_of_nonneg
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) fun _ _ _ => wavePositive ..
    · exact Finset.sum_nonneg fun _ _ => wavePositive ..
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add_left sub _) (by positivity))
  simp only [wingSignal,wingPower,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_left_comm a]
  apply le_trans (le_abs_self _)
  rw [abs_mul,abs_mul,abs_of_pos ha]
  exact mul_le_mul (beltWidth j n l (Finset.mem_filter.mp hi).1 lo)
    (overlapBound ..) (by positivity) (by positivity)

end LightDeflection.Dynamic.Flyby.Modes
