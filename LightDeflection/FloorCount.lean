import LightDeflection.FloorRest
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

/-- Cap each sample so one arbitrarily large event cannot certify persistence. -/
def extraSample (n m k : ℕ) :=
  min 1 ((max 0 (nextSpeed n (2*m) k - freeSpeed n (2*m) k))^2)

def extraMean (n m : ℕ) :=
  pitchStep n * ∑ k ∈ Finset.Ico m (76*n), extraSample n m k

theorem extraBound (n m k : ℕ) :
    361/2 * extraSample n m k ≤ motionAt n (2*m) (k+1) := by
  rw [← speedEnergy]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (min_le_right ..).trans
  exact pow_le_pow_left₀ (le_max_left ..) (max_le (Real.sqrt_nonneg _)
    (sub_le_self _ (Real.sqrt_nonneg _))) 2

theorem extraEnergy (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    361/2 * extraMean n m ≤ workMean n m := by
  rw [extraMean,mul_left_comm,meanExact _ _ hn hm,Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by unfold pitchStep PulseSpeed.mesh; positivity)
  apply (Finset.sum_le_sum (fun k _ => extraBound n m k)).trans
  have p : ∑ k ∈ Finset.range (76*n), motionAt n (2*m) (k+1) = sumMotion n (2*m) (76*n) := by
    have t := Finset.sum_range_sub (motionAt n (2*m)) (76*n)
    rw [Finset.sum_sub_distrib,stillMotion n (2*m) 0 hn (by omega)] at t
    rw [sumMotion,Finset.sum_range_succ]
    linarith only [t]
  rw [← p]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun k hk => Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
    (fun _ _ _ => motionPos ..)

theorem extraCount (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (r : m ≤ 2*n)
    (b : ℝ) (hb : 0 < b) :
    extraMean n m ≤ 76*b^2 + activeFraction n m b := by
  let p := testShot 76 n
  let I := Finset.Ico m (76*n)
  have h (k : ℕ) (hk : k ∈ I) :
      extraSample n m k ≤ b^2 + (if b ≤ kickSize p m k then (1:ℝ) else 0) := by
    split
    · exact (min_le_left ..).trans (le_add_of_nonneg_left (sq_nonneg b))
    · rename_i e
      rw [add_zero]
      apply (min_le_right ..).trans
      obtain ⟨l,u⟩ := Finset.mem_Ico.mp hk
      exact pow_le_pow_left₀ (le_max_left ..) (max_le hb.le
        (sub_le_iff_le_add'.mpr ((freeStepError n m k hm r l u).trans
          (add_le_add_right (le_of_not_ge e) _)))) 2
  have a := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
      nsmul_eq_mul,nsmul_eq_mul,mul_one] at a
  have c : (I.card : ℝ) ≤ 76*(n:ℝ) := by
    exact_mod_cast (show I.card ≤ 76*n by simp [I])
  have d : pitchStep n * (76*(n:ℝ)*b^2) = 76*b^2 := by
    unfold pitchStep PulseSpeed.mesh
    field_simp
  have g := mul_le_mul_of_nonneg_left
    (a.trans (add_le_add_left (mul_le_mul_of_nonneg_right c (sq_nonneg b)) _))
    (by unfold pitchStep PulseSpeed.mesh; positivity : 0 ≤ pitchStep n)
  rw [mul_add,d] at g
  exact g

end LightDeflection.Receiver
