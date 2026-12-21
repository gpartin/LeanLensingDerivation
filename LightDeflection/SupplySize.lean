import LightDeflection.WakeBudget
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

theorem realPairBound (a b : ℂ) : |dotR a b| ≤ ‖a‖*‖b‖ := by
  have h := Complex.abs_re_le_norm (a*star b)
  rw [norm_mul,norm_star] at h
  exact h

def pairLength (a b : ℂ) := Real.sqrt (Complex.normSq a + Complex.normSq b)

theorem pairLengthSq (a b : ℂ) : pairLength a b ^ 2 = ‖a‖^2 + ‖b‖^2 := by
  rw [pairLength,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,Real.sq_sqrt (by positivity)]

theorem pairBound (a b x y : ℂ) :
    |(dotR a x + dotR b y)/2| ≤ pairLength a b * pairLength x y / 2 := by
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply ((abs_add_le _ _).trans (add_le_add (realPairBound ..) (realPairBound ..))).trans
  apply le_of_sq_le_sq _ (by unfold pairLength; positivity)
  rw [mul_pow,pairLengthSq,pairLengthSq]
  nlinarith only [sq_nonneg (‖a‖*‖y‖ - ‖b‖*‖x‖)]

theorem totalPairBound {ι : Type} (s : Finset ι) (f a b : ι → ℝ)
    (h : ∀ i ∈ s, |f i| ≤ a i * b i / 2) :
    |∑ i ∈ s, f i| ≤ Real.sqrt ((∑ i ∈ s, (a i)^2) * ∑ i ∈ s, (b i)^2) / 2 := by
  apply ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h)).trans
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right
    (Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq s a b)) (by norm_num)

end LightDeflection.Receiver
