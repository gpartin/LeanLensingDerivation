import LightDeflection.Response

noncomputable section
namespace LightDeflection
open LeanEinstein LeanEinstein.Stage2 LeanMetric.Regulation

/-- Rational bracket, independent of any floating point computation. -/
theorem rootBracket : 1.3309465 < F ∧ F < 1.3309466 := by
  have hp : shell X Z 1.3309465 < 0 ∧ 0 < shell X Z 1.3309466 ∧ X+Z < 1 := by
    norm_num [shell, X, Z, bath, Stage2.slope, w]
  have increasing {a b : ℝ} (ha : 1 ≤ a) (hb : a ≤ b) :
      shell X Z a ≤ shell X Z b := by
    have e : shell X Z b - shell X Z a = (b-a)*(a+b-1-X-Z) := by
      unfold shell; ring
    exact sub_nonneg.mp (e.symm ▸ mul_nonneg (sub_nonneg.mpr hb) (by linarith [hp.2.2]))
  obtain ⟨hf,h,_⟩ := data
  constructor
  · by_contra! hle
    linarith [increasing hf.le hle,hp.1]
  · by_contra! hle
    linarith [increasing (by norm_num : (1:ℝ) ≤ 1.3309466) hle,hp.2.1]

theorem coefficient : 0.02975 < -2*eta ∧ -2*eta < 0.02976 := by
  obtain ⟨hf,root,dg⟩ := data
  have h : eta * (F^2-X) = X*(F-1-15*(X-1)^4*F) := by
    have hh : F^2-X = F*(2*F-1-X-Z) := by
      unfold shell at root
      linear_combination -root
    rw [hh,eta,← dg]
    field_simp [show F ≠ 0 by linarith]
  have hp : 0 < F^2-X := by nlinarith [reference.2.1]
  have hl := rootBracket.1
  have hu := rootBracket.2
  have ls : 1.3309465^2 < F^2 := by nlinarith
  have us : F^2 < 1.3309466^2 := by nlinarith
  constructor <;> rw [← mul_lt_mul_iff_left₀ hp, mul_assoc (-2), h] <;>
    unfold X <;> linarith only [hl,hu,ls,us]

end LightDeflection
