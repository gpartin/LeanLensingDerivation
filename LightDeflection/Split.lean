import LightDeflection.Boundary
import LightDeflection.Readout

noncomputable section
namespace LightDeflection.Boundary

def fastPower := high F slow * through (Real.sqrt F)
def slowPower := low F slow * through (Real.sqrt slow)
def share := slowPower / (fastPower + slowPower)

theorem slowBracket : 0.476471 < slow ∧ slow < 0.476472 := by
  have hp : 0 < F := by linarith [data.1]
  unfold slow
  rw [lt_div_iff₀ hp,div_lt_iff₀ hp]
  unfold X
  constructor <;> linarith only [rootBracket.1,rootBracket.2]

theorem projections :
    0.61268 < high F slow ∧ high F slow < 0.61270 ∧
    0.38730 < low F slow ∧ low F slow < 0.38732 := by
  have h : 0 < F-slow := by linarith [slowBracket.2,data.1]
  unfold high low
  refine ⟨?_,?_,?_,?_⟩ <;> first | rw [lt_div_iff₀ h] | rw [div_lt_iff₀ h]
  all_goals linarith only [rootBracket.1,rootBracket.2,slowBracket.1,slowBracket.2]

theorem passBands :
    0.99489 < through (Real.sqrt F) ∧ through (Real.sqrt F) < 0.99494 ∧
    0.96638 < through (Real.sqrt slow) ∧ through (Real.sqrt slow) < 0.96646 := by
  have f := Real.sqrt_nonneg F
  have l := Real.sqrt_nonneg slow
  have ff := Real.sq_sqrt (show 0 ≤ F by linarith [data.1])
  have ll := Real.sq_sqrt splitSpeeds.1.le
  have a : 1.15366 < Real.sqrt F := by nlinarith only [ff,f,rootBracket.1]
  have b : Real.sqrt F < 1.15367 := by nlinarith only [ff,f,rootBracket.2]
  have c : 0.69026 < Real.sqrt slow := by nlinarith only [ll,l,slowBracket.1]
  have d : Real.sqrt slow < 0.69028 := by nlinarith only [ll,l,slowBracket.2]
  unfold through
  have u : 0 < (Real.sqrt F+1)^2 := by positivity
  have v : 0 < (Real.sqrt slow+1)^2 := by positivity
  refine ⟨(lt_div_iff₀ u).mpr ?_,(div_lt_iff₀ u).mpr ?_,
    (lt_div_iff₀ v).mpr ?_,(div_lt_iff₀ v).mpr ?_⟩
  all_goals linarith only [a,b,c,d,ff,ll,rootBracket.1,rootBracket.2,slowBracket.1,slowBracket.2]

theorem powers :
    0.60954 < fastPower ∧ fastPower < 0.60961 ∧
    0.37427 < slowPower ∧ slowPower < 0.37434 := by
  obtain ⟨a,b,c,d⟩ := projections
  obtain ⟨e,f,g,h⟩ := passBands
  unfold fastPower slowPower
  refine ⟨?_,?_,?_,?_⟩
  · exact lt_trans (by linarith) (mul_lt_mul_of_pos_right a (by linarith : 0 < through (Real.sqrt F)))
  · exact lt_trans (mul_lt_mul_of_pos_right b (by linarith : 0 < through (Real.sqrt F))) (by linarith)
  · exact lt_trans (by linarith) (mul_lt_mul_of_pos_right c (by linarith : 0 < through (Real.sqrt slow)))
  · exact lt_trans (mul_lt_mul_of_pos_right d (by linarith : 0 < through (Real.sqrt slow))) (by linarith)

theorem innerShare : 0.3803 < share ∧ share < 0.3806 := by
  obtain ⟨a,b,c,d⟩ := powers
  have h : 0 < fastPower+slowPower := by linarith
  unfold share
  rw [lt_div_iff₀ h,div_lt_iff₀ h]
  constructor <;> linarith

theorem net : -0.755 < combined share ∧ combined share < -0.753 := by
  obtain ⟨a,b⟩ := innerShare
  obtain ⟨c,d⟩ := coefficient
  have h : combined share = -2*eta*(1-2*share)-2*share := by
    unfold combined innerEta; ring
  rw [h]
  have he : 0 < 1-2*share := by linarith
  constructor <;> linarith [mul_lt_mul_of_pos_right c he,mul_lt_mul_of_pos_right d he]

end LightDeflection.Boundary
