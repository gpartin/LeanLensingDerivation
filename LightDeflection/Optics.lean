import LightDeflection.Bounds
import LightDeflection.Phase
import LightDeflection.Flux

/-! Static weak eikonal. Distances and wave numbers use the common ambient scale. -/
noncomputable section
namespace LightDeflection
open Filter Topology LeanMetric.Rays

def phase (m b L z s : ℝ) := z + s*correction eta m b L z
def longitudinal (m b z s : ℝ) := 1+s*(eta*m/dist b z)
def transverse (m b L z s : ℝ) := s*heading eta m b L z

theorem phaseGradient {b : ℝ} (hb : 0 < b) (m L z s : ℝ) :
    HasDerivAt (fun x => phase m b L x s) (longitudinal m b z s) z ∧
    HasDerivAt (fun y => phase m y L z s) (transverse m b L z s) b := by
  obtain ⟨a,d⟩ := gradient eta m L z hb
  exact ⟨(hasDerivAt_id' z).add (a.const_mul s), (d.const_mul s).const_add z⟩

def defect (m b L z s : ℝ) :=
  longitudinal m b z s ^ 2 + transverse m b L z s ^ 2 - indexSq (s*(m/dist b z))

set_option maxHeartbeats 1500000 in
theorem firstOrder (m b L z : ℝ) :
    defect m b L z 0 = 0 ∧ HasDerivAt (defect m b L z) 0 0 := by
  constructor
  · simp [defect,longitudinal,transverse,base]
  have a := (((hasDerivAt_id' (0:ℝ)).mul_const (eta*m/dist b z)).const_add 1).pow 2
  have d := ((hasDerivAt_id' (0:ℝ)).mul_const (heading eta m b L z)).pow 2
  have e : HasDerivAt indexSq (2*eta) (0*(m/dist b z)) := by rw [zero_mul]; exact response
  have h := (a.add d).sub (e.comp 0 ((hasDerivAt_id' (0:ℝ)).mul_const (m/dist b z)))
  simp only [zero_mul,one_mul,add_zero,Nat.cast_ofNat,Nat.reduceSub,pow_one,
    mul_one,mul_zero] at h
  rw [show 2 * (eta*m/dist b z) - 2*eta*(m/dist b z) = 0 by ring] at h
  exact h

/-- Signed derivative of the phase angle at a finite exit plane. -/
theorem outwardAngle {m b L : ℝ} (hm : 0 < m) (hb : 0 < b) (hl : 0 < L) :
    0 < deriv (angle eta m b L) 0 := by
  rw [(angleRate _ _ _ _).deriv, exitHeading]
  have hn : eta < 0 := outward
  have hc : 0 < -(2*eta*m/b) :=
    neg_pos.mpr (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by norm_num) hn) hm) hb)
  exact mul_pos hc (by positivity)

theorem noFlight (m b : ℝ) : deriv (angle eta m b 0) 0 = 0 := by
  rw [(angleRate _ _ _ _).deriv, exitHeading]
  simp

/-- A local plane-mode test. The position-dependent mode may change with
strength. The positive forward flux cancels out of the measured angle. -/
theorem fluxAngle {m b L : ℝ} {r p u v f ω : ℝ → ℝ}
    (modes : ∀ᶠ s in 𝓝 (0:ℝ), eigen (r s) (p s) (u s) (v s) (f s) ∧
      u s ≠ 0 ∧ 0 < f s ∧ 0 < ω s) :
    HasDerivAt (fun s => Real.arctan
      (flux (r s) (p s) (u s) (v s) (ω s) (transverse m b L L s) /
       flux (r s) (p s) (u s) (v s) (ω s) (longitudinal m b L s)))
      (heading eta m b L L) 0 := by
  apply (angleRate eta m b L).congr_of_eventuallyEq
  have c : ContinuousAt (longitudinal m b L) 0 := by unfold longitudinal; fun_prop
  have pos : 0 < longitudinal m b L 0 := by simp [longitudinal]
  filter_upwards [modes,c.eventually (lt_mem_nhds pos)] with s hs hk
  obtain ⟨h,a,d,w⟩ := hs
  exact congrArg Real.arctan (fluxSlope h a d w hk _).2
end LightDeflection
