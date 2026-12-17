import LightDeflection.WeakBound
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Optimize the free scale, including zero reference power. -/
theorem optimizeScale {P E R : ℝ} (r : 0 ≤ R)
    (h : ∀ t : ℝ, 0 ≤ t → t * |P| ≤ E + t^2 * R) :
    |P| ≤ 2 * Real.sqrt (E*R) := by
  have e : 0 ≤ E := by simpa using h 0 le_rfl
  have p := abs_nonneg P
  rcases r.eq_or_lt with z | pos
  · subst R
    by_contra! u
    rw [mul_zero,Real.sqrt_zero,mul_zero] at u
    have v := h ((E+1)/|P|) (by positivity)
    rw [div_mul_cancel₀ _ u.ne',mul_zero,add_zero] at v
    linarith
  have v := h (|P|/(2*R)) (by positivity)
  field_simp at v
  have sq : |P|^2 ≤ 4 * (E*R) := by nlinarith only [v]
  nlinarith only [sq,Real.sq_sqrt (mul_nonneg e pos.le),Real.sqrt_nonneg (E*R),p]

def loss (E R : ℝ) := E + 2*Real.sqrt (E*R)

theorem combineCosts {T A P E R : ℝ} (h : |T - (A + P)| ≤ E)
    (p : |P| ≤ 2 * Real.sqrt (E*R)) : |T-A| ≤ loss E R := by
  rw [show T-A = T-(A+P)+P by ring]
  exact (abs_add_le _ _).trans (add_le_add h p)

end LightDeflection.Dynamic
