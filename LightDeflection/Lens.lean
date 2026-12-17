import LightDeflection.Split
import LightDeflection.Point

noncomputable section
namespace LightDeflection.Boundary
open Filter Topology LeanEinstein.Stage2
open scoped LeanEinstein.Stage2

/-- Apply the two projectors to a unit χ trace and zero area trace.
Both reconstructed field modes have the indicated actual principal flux. -/
theorem transmittedModes {r p : ℝ} (hr : r ≠ 0)
    (hx : r^2/361 = X) (hz : p^2/361 = Z) :
    ∃ a d b v w : ℝ,
      a+b = 1 ∧ d+(-d) = 0 ∧ a*b+d*(-d) = 0 ∧
      wedge r p a v = d ∧ wedge r p b w = -d ∧
      eigen r p a v F ∧ eigen r p b w slow ∧
      flux r p (transmitted (Real.sqrt F)*a) (transmitted (Real.sqrt F)*v)
        1 (1/Real.sqrt F) = fastPower ∧
      flux r p (transmitted (Real.sqrt slow)*b) (transmitted (Real.sqrt slow)*w)
        1 (1/Real.sqrt slow) = slowPower := by
  obtain ⟨hl,hl',hf,hs,hp⟩ := splitSpeeds
  have ht : (p/19)^2 = Z := by rw [← hz]; ring
  obtain ⟨sum,orth,a,b,u,v⟩ := project (hl'.trans hf) hs hp ht
  rw [← hx,← hz] at u v
  obtain ⟨v₁,d₁,e₁⟩ := liftMode hr u
  obtain ⟨v₂,d₂,e₂⟩ := liftMode hr v
  have hf' : 0 < F := by linarith
  refine ⟨high F slow,side (p/19) F slow,low F slow,v₁,v₂,sum,add_neg_cancel _,?_,
    d₁,d₂,e₁,e₂,?_,?_⟩
  · rw [orth]; ring
  · have modeF : eigen r p (high F slow) v₁ ((Real.sqrt F)^2) := by
      rw [Real.sq_sqrt hf'.le]; exact e₁
    rw [power modeF,d₁,a,(balance (Real.sqrt_pos.mpr hf')).1,mul_comm]
    rfl
  · have modeL : eigen r p (low F slow) v₂ ((Real.sqrt slow)^2) := by
      rw [Real.sq_sqrt hl.le]; exact e₂
    rw [power modeL,d₂,b,(balance (Real.sqrt_pos.mpr hl)).1,mul_comm]
    rfl

def returned := high F slow * (reflected (Real.sqrt F))^2 +
  low F slow * (reflected (Real.sqrt slow))^2

theorem conservation : returned + (fastPower + slowPower) = 1 := by
  obtain ⟨hl,hl',hf,hs,hp⟩ := splitSpeeds
  have a := (balance (Real.sqrt_pos.mpr (show 0 < F by linarith))).2
  have b := (balance (Real.sqrt_pos.mpr hl)).2
  have sum : high F slow + low F slow = 1 := by
    unfold high low
    field_simp [(sub_pos.mpr (hl'.trans hf)).ne']
    ring
  unfold returned fastPower slowPower
  linear_combination high F slow * a + low F slow * b + sum

theorem lens {b L : ℝ} (hb : 0 < b) (hl : 0 < L) :
    0.01605 < returned ∧ returned < 0.01619 ∧
    0.3803 < share ∧ share < 0.3806 ∧
    deriv (angularMean (fun _ => share) mu b L) 0 < 0 ∧
    Tendsto (fun t => deriv (angularMean (fun _ => share) mu b t) 0)
      atTop (𝓝 (combined share * (mu/b))) ∧
    -0.755 < combined share ∧ combined share < -0.753 := by
  obtain ⟨a,d,e,f⟩ := powers
  refine ⟨by linarith [conservation],by linarith [conservation],innerShare.1,
    innerShare.2,?_,meanDistant _ (by fun_prop) mu b,net⟩
  rw [meanRate _ (by fun_prop)]
  have h : combined share < 0 := by linarith [net.2]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h (div_pos mu_pos hb))
    (div_pos hl (dist_pos hb L))

end LightDeflection.Boundary
