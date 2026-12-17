import LightDeflection.Lens

noncomputable section
namespace LightDeflection.Boundary
open MeasureTheory

/-- Measured normal modal flux as a function of detector time, from
exitFlux multiplied by the squared projection of the incident trace. -/
def record (v : ℝ → ℝ) (P c z t : ℝ) := P * v (t-(1/c)*z)^2

def captured (v : ℝ → ℝ) (P c z : ℝ) := ∫ t, record v P c z t

theorem totalCapture (v : ℝ → ℝ) (P c z : ℝ) :
    captured v P c z = P * ∫ t, (v t)^2 := by
  unfold captured record
  rw [integral_const_mul]
  exact congrArg (P * ·) (integral_sub_right_eq_self (fun t => v t ^ 2) ((1/c)*z))

theorem fullWindow (v : ℝ → ℝ) (z : ℝ) (lit : 0 < ∫ t, (v t)^2) :
    let f := captured v fastPower (Real.sqrt F) z
    let l := captured v slowPower (Real.sqrt slow) z
    0 < f ∧ 0 < l ∧ l/(f+l) = share ∧ combined (l/(f+l)) < 0 := by
  have hf : 0 < fastPower := by linarith [powers.1]
  have hl : 0 < slowPower := by linarith [powers.2.2.1]
  have e : ∀ E : ℝ, 0 < E → slowPower*E/(fastPower*E+slowPower*E) = share := by
    intro E he
    unfold share
    rw [← add_mul,mul_div_mul_right _ _ he.ne']
  simp only [totalCapture,e _ lit]
  exact ⟨mul_pos hf lit,mul_pos hl lit,trivial,by linarith [net.2]⟩

theorem arrivals {z : ℝ} (hz : 0 < z) :
    (1/Real.sqrt F)*z < (1/Real.sqrt slow)*z := by
  obtain ⟨l,a,b,_⟩ := splitSpeeds
  exact mul_lt_mul_of_pos_right
    (one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr l)
      (Real.sqrt_lt_sqrt l.le (a.trans b))) hz

/-- For a causal flash, a detector that closes before the slow arrival
cannot register the inward pulse. -/
theorem early {v : ℝ → ℝ} (causal : ∀ t, t < 0 → v t = 0) {t z : ℝ}
    (before : t < (1/Real.sqrt slow)*z) :
    record v slowPower (Real.sqrt slow) z t = 0 ∧ 0 < combined 0 := by
  constructor
  · rw [record,causal _ (sub_neg.mpr before)]
    ring
  · simp only [combined,sub_zero,one_mul,zero_mul,add_zero]
    linarith [coefficient.1]

end LightDeflection.Boundary
