import LightDeflection.PulseTones
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
noncomputable section
namespace LightDeflection.PulseSpeed
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes


theorem chord (x : ℝ) : ‖circle x - 1‖ = |x| * |Real.sinc (x/2)| := by
  by_cases h : x = 0
  · simp [h,circle,Complex.ext_iff]
  have p : x/2 ≠ 0 := by positivity
  rw [Real.sinc_of_ne_zero p,abs_div,abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  rw [show |x| * (|Real.sin (x/2)| / (|x|/2)) = 2*|Real.sin (x/2)| by field_simp]
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← Complex.normSq_eq_norm_sq,mul_pow,sq_abs]
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,circle]
  have a : Real.cos x = 1-2*(Real.sin (x/2))^2 := by
    rw [← Real.cos_two_mul_eq_one_sub,show 2*(x/2)=x by ring]
  nlinarith only [Real.sin_sq_add_cos_sq x,a]

theorem shapeIdentity {m : ℕ} (hm : 0 < m) (s : ℝ) :
    ‖shape m s‖ * |Real.sinc (s/(m:ℝ)/2)| = |Real.sinc (s/2)| := by
  have m0 : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have r : 0 < (m:ℝ) := by positivity
  by_cases h : s = 0
  · have c : circle 0 = 1 := by apply Complex.ext <;> simp [circle]
    simp [h,shape,c,m0]
  have e (j : ℕ) : circle (s*band m j) = (circle (s/m))^j := by
    rw [circlePow,band]; congr 1; ring
  have a : (m:ℂ)*shape m s*(circle (s/m)-1) = circle s - 1 := by
    simp only [shape,e]
    rw [← mul_assoc,mul_inv_cancel₀ m0,one_mul,geom_sum_mul,circlePow,
      mul_div_cancel₀ _ r.ne']
  have d := congrArg norm a
  rw [norm_mul,norm_mul,Complex.norm_natCast,chord,chord,abs_div,abs_of_pos r] at d
  apply mul_left_cancel₀ (abs_ne_zero.mpr h)
  convert d using 1
  field_simp

theorem localized (s : ℝ) :
    Tendsto (fun m => ‖shape m s‖) atTop (𝓝 |Real.sinc (s/2)|) := by
  have u : Tendsto (fun m : ℕ => s/(m:ℝ)/2) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x:=s)).div_atTop
      (tendsto_natCast_atTop_atTop (R:=ℝ))).div_const 2
  have z : Tendsto (fun m : ℕ => |Real.sinc (s/(m:ℝ)/2)|) atTop (𝓝 1) := by
    simpa using (Real.continuous_sinc.continuousAt.tendsto.comp u).abs
  have a := (tendsto_const_nhds (x:=|Real.sinc (s/2)|)).div z one_ne_zero
  rw [div_one] at a
  apply a.congr'
  filter_upwards [eventually_gt_atTop 0,z.eventually (lt_mem_nhds zero_lt_one)] with m hm p
  exact (div_eq_iff (ne_of_gt p)).mpr (shapeIdentity hm s).symm

def signal (y z t : ℝ) := |Real.sinc ((deriv pitch y*z-t)/2)|

theorem peak {y : ℝ} (h : High y) (t : ℝ) :
    0 < (deriv pitch y)⁻¹ ∧ signal y ((deriv pitch y)⁻¹*t) t = 1 ∧
    ∀ z, z ≠ (deriv pitch y)⁻¹*t → signal y z t < 1 ∧
      signal y z t ≤ 2 / |deriv pitch y*z-t| := by
  have p := positiveDelay h
  refine ⟨inv_pos.mpr p,by simp [signal,p.ne'],?_⟩
  intro z hz
  have a : deriv pitch y*z-t ≠ 0 := sub_ne_zero.mpr (fun e =>
    hz (by rw [← e,inv_mul_cancel_left₀ p.ne']))
  have b : (deriv pitch y*z-t)/2 ≠ 0 := by positivity
  unfold signal
  rw [Real.sinc_of_ne_zero b,abs_div]
  constructor
  · exact (div_lt_one (abs_pos.mpr b)).mpr (Real.abs_sin_lt_abs b)
  · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [show (2:ℝ) / |deriv pitch y*z-t| * (|deriv pitch y*z-t|/2) = 1 by field_simp]
    exact Real.abs_sin_le_one _

end LightDeflection.PulseSpeed
