import LightDeflection.WakeScore
noncomputable section
namespace LightDeflection.Receiver
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic hiding ratio
open LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes hiding A B
open LightDeflection.PulseSpeed
open LightDeflection.MaxwellReuse
open LightDeflection.PulseComparison
set_option maxHeartbeats 1200000
open LightDeflection.EntranceTiming

/-- Variation after removing a proposed carrier w. Includes the two ends. -/
def variation (w : ℂ) (f : ℕ → ℂ) (m N : ℕ) :=
  ‖f m‖ + ‖f N‖ + ∑ k ∈ Finset.Ico m N, ‖f (k+1) - w*f k‖

theorem abel (z w : ℂ) (f : ℕ → ℂ) {m N : ℕ} (h : m ≤ N) :
    (1-star z*w)*(track z f N - track z f m) =
      star z^(m+1)*f m - star z^(N+1)*f N +
      ∑ k ∈ Finset.Ico m N, star z^(k+2)*(f (k+1)-w*f k) := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ N h ih =>
    rw [Finset.sum_Ico_succ_top h,show track z f (N+1) =
      track z f N + star z^(N+1)*f N from Finset.sum_range_succ _ _,
      show star z^(N+2) = star z^(N+1)*star z from pow_succ _ _]
    linear_combination ih

theorem gapBound {z : ℂ} (u : unit z) (w : ℂ) (f : ℕ → ℂ)
    {m N : ℕ} (h : m ≤ N) :
    ‖z-w‖ * remainder z f m N ≤ variation w f m N := by
  have d : ‖z‖ = 1 := by
    have e := norm_unit u
    rw [Complex.normSq_eq_norm_sq] at e
    nlinarith [norm_nonneg z]
  have gap : ‖z-w‖ = ‖1-star z*w‖ := by
    rw [← show star z*z = 1 from u,← mul_sub,norm_mul,norm_star,d,one_mul]
  rw [remainder,gap,← norm_mul,abel z w f h]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · apply (norm_sub_le _ _).trans
    simp [norm_pow,d]
  · apply (norm_sum_le _ _).trans
    exact Finset.sum_le_sum fun k _ => by simp [norm_pow,d]

theorem gapPair {z : ℂ} (u : unit z) (w : ℂ) (f : ℕ → ℂ)
    {m N : ℕ} (h : m ≤ N) {g : ℝ} (a : g ≤ ‖z-w‖) (b : g ≤ ‖star z-w‖) :
    g * later z f m N ≤ 2*variation w f m N := by
  have v : unit (star z) := by unfold unit; rw [star_star,mul_comm]; exact u
  have e := (mul_le_mul_of_nonneg_right a (show 0 ≤ remainder z f m N from norm_nonneg _)).trans
    (gapBound u w f h)
  have r := (mul_le_mul_of_nonneg_right b (show 0 ≤ remainder (star z) f m N from norm_nonneg _)).trans
    (gapBound v w f h)
  rw [later,mul_add,two_mul]
  exact add_le_add e r

end LightDeflection.Receiver
