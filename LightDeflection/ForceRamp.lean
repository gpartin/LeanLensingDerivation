import LightDeflection.ForceSurvival
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def pulseKick (p : Shot) (m k : ℕ) :=
  star alpha^(k+1) * chiDrive (p.run (k+1)) (p.station m)

def ramp (p : Shot) (m N : ℕ) :=
  ∑ k ∈ Finset.Ico m N, (((N:ℝ)-k) * (pulseKick p m k).re)

theorem projectedSum (p : Shot) (m N : ℕ) :
    projected p m N = ∑ k ∈ Finset.Ico m N, (pulseKick p m k).re := by
  rw [projected,Complex.re_sum]
  rfl

theorem rampSum (p : Shot) {m N : ℕ} (h : m ≤ N) :
    (∑ k ∈ Finset.Ico m N, projected p m (k+1)) = ramp p m N := by
  have g (f : ℕ → ℝ) :
      (∑ k ∈ Finset.Ico m N, ∑ j ∈ Finset.Ico m (k+1), f j) =
      ∑ k ∈ Finset.Ico m N, (((N:ℝ)-k) * f k) := by
    induction N, h using Nat.le_induction with
    | base => simp
    | succ N h ih =>
      rw [Finset.sum_Ico_succ_top h,ih,Finset.sum_Ico_succ_top h,
        Finset.sum_Ico_succ_top h,← add_assoc,← Finset.sum_add_distrib]
      apply congrArg₂ (· + ·)
      · apply Finset.sum_congr rfl
        intro k _
        push_cast
        ring
      · push_cast
        ring
  simp_rw [projectedSum]
  exact g (fun k => (pulseKick p m k).re)

theorem projectedBound (p : Shot) {m N : ℕ} (h : m ≤ N) :
    |projected p m N| ≤ p.tailScore m N := by
  unfold projected Shot.tailScore wakeAt later
  rw [interval alpha _ h]
  exact (Complex.abs_re_le_norm _).trans ((le_add_of_nonneg_right (norm_nonneg _)).trans
    (le_add_of_nonneg_right (add_nonneg (norm_nonneg _) (norm_nonneg _))))

theorem rampFloor (p : Shot) {m N : ℕ} (h : m ≤ N) (t : ℝ) :
    2*t*ramp p m N - ((N-m:ℕ):ℝ)*t^2 ≤ trailMass p m N := by
  have w (k : ℕ) (hk : k ∈ Finset.Ico m N) :
      2*t*projected p m (k+1) - t^2 ≤ p.tailScore m (k+1) ^ 2 := by
    have b := projectedBound p (show m ≤ k+1 from
      (Finset.mem_Ico.mp hk).1.trans (Nat.le_succ k))
    have u := pow_le_pow_left₀ (abs_nonneg _) b 2
    rw [sq_abs] at u
    nlinarith only [u,sq_nonneg (t-projected p m (k+1))]
  have g := Finset.sum_le_sum w
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, rampSum p h, Finset.sum_const,
    Nat.card_Ico,nsmul_eq_mul] at g
  exact g

end LightDeflection.Receiver
