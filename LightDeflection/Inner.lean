import LightDeflection.Bounds
import LightDeflection.Phase

noncomputable section
namespace LightDeflection
open Filter Topology LeanMetric LeanMetric.Rays

def slow := X / F
def innerEta := 1 - eta
def innerIndex (d : ℝ) := 1 / ((1-d)^2 * indexSq d)

theorem splitSpeeds : 0 < slow ∧ slow < 1 ∧ 1 < F ∧
    F + slow = 1 + X + Z ∧ F * slow = X := by
  have hx := reference.1
  have h := data.1
  have hp : 0 < F := by linarith
  have root := data.2.1
  unfold Regulation.shell at root
  unfold slow
  refine ⟨div_pos hx hp,(div_lt_one hp).mpr (by linarith [reference.2.1]),h,?_,?_⟩
  · field_simp
    linarith
  · field_simp

private theorem ratio {x f y g : ℝ} (hx : x ≠ 0) (hf : f ≠ 0) (hy : y ≠ 0) (hg : g ≠ 0) :
    (x/f)/((x*y)/g) = 1/(y*(f/g)) := by field_simp

theorem innerIsMetric :
    ∀ᶠ d : ℝ in 𝓝 0, innerIndex d =
      slow / Interval.spatial (X*(1-d)^2) (Ranging.exterior A (X*(1-d)^2)) := by
  have p : 0 < F := by linarith [data.1]
  have h : ContinuousAt (fun d : ℝ => speedSq (X*(1-d)^2)) 0 := by
    have e : ContinuousAt speedSq (X*(1-(0:ℝ))^2) := by simpa using smooth.continuousAt
    exact e.comp (f := fun d : ℝ => X*(1-d)^2) (by fun_prop)
  have e : 0 < speedSq (X*(1-(0:ℝ))^2) := by simpa [F] using p
  filter_upwards [h.eventually (lt_mem_nhds e),gt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with d hd hd'
  exact (ratio reference.1.ne' p.ne' (pow_ne_zero 2 (sub_pos.mpr hd').ne') hd.ne').symm

theorem innerResponse : innerIndex 0 = 1 ∧ HasDerivAt innerIndex (2*innerEta) 0 := by
  refine ⟨by simp [innerIndex,base],?_⟩
  have h : HasDerivAt (fun d : ℝ => (1-d)^2) (-2) 0 := by
    convert ((hasDerivAt_id' (0:ℝ)).const_sub 1).pow 2 using 1
    norm_num
  have hh := (hasDerivAt_const (0:ℝ) (1:ℝ)).div (h.mul response) (by simp [base])
  simp only [Pi.mul_apply,sub_zero,one_pow,base,mul_one,one_mul,zero_sub,div_one] at hh
  rw [show 2*innerEta = -(-2 + 2*eta) by unfold innerEta; ring]
  exact hh

theorem innerCoefficient : -2.02976 < -2*innerEta ∧ -2*innerEta < -2.02975 := by
  unfold innerEta
  constructor <;> linarith [coefficient.1,coefficient.2]

theorem innerTurn {b m L : ℝ} (hb : 0 < b) (hm : 0 < m) (hl : 0 < L) :
    deriv (angle innerEta m b L) 0 < 0 := by
  rw [(angleRate _ _ _ _).deriv,exitHeading]
  have hi : 0 < innerEta := by linarith [innerCoefficient.2]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)

end LightDeflection
