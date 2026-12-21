import LightDeflection.CycleInput
import LightDeflection.CycleSeed
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

theorem slipGrowth {u x y : ℂ} (hu : unit u) (m N : ℕ)
    {a b : ℝ} (ha : 0 ≤ a) (h : a * ‖u^N*x-u^m*y‖ ≤ b) :
    a*‖x‖ ≤ b + a*‖y‖ := by
  have t := norm_sub_norm_le (u^N*x) (u^m*y)
  rw [norm_mul,norm_mul (u^m),phaseNorm (unit_pow hu N),phaseNorm (unit_pow hu m),
    one_mul,one_mul] at t
  linarith only [h,mul_le_mul_of_nonneg_left t ha]

theorem lateSlips (n m N : ℕ) (hm : 0 < m) (r : m ≤ 2*n) (le : m ≤ N) :
    0.36 * ‖slipC n N (2*m)‖ ≤ variation 1 (axialInput n (2*m) true) m N +
      0.36 * (35*(2/361:ℝ)^m) ∧
    0.8 * ‖slipP n N (2*m)‖ ≤ variation 1 (axialInput n (2*m) false) m N := by
  have a : 0.36 ≤ ‖star alpha-1‖ := by
    have e := Complex.im_le_norm (1-star alpha)
    rw [norm_sub_rev] at e
    simp only [Complex.sub_im,Complex.one_im,Complex.star_def,Complex.conj_im,zero_sub,neg_neg] at e
    exact LightDeflection.MaxwellReuse.alphaBounds.2.2.1.le.trans e
  have b : 0.8 ≤ ‖star beta-1‖ := by
    have e := Complex.im_le_norm (1-star beta)
    rw [norm_sub_rev] at e
    simp only [Complex.sub_im,Complex.one_im,Complex.star_def,Complex.conj_im,zero_sub,neg_neg] at e
    exact LightDeflection.MaxwellReuse.betaBounds.2.le.trans e
  have s := receiverSlip n m hm r
  have t := axialVariation n (2*m) 1 le
  have f := slipGrowth reference_rotors.1 m N (by norm_num : (0:ℝ) ≤ 0.36)
    ((mul_le_mul_of_nonneg_right a (norm_nonneg _)).trans t.1)
  have g := slipGrowth reference_rotors.2.1 m N (by norm_num : (0:ℝ) ≤ 0.8)
    ((mul_le_mul_of_nonneg_right b (norm_nonneg _)).trans t.2)
  rw [show ((2*m:ℕ):ℤ) = 2*(m:ℤ) by omega] at f g
  rw [s.2.2,norm_zero,mul_zero,add_zero] at g
  exact ⟨by linarith only [f,s.2.1],g⟩

end LightDeflection.Receiver
