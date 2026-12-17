import LightDeflection.Point
import LightDeflection.Flux
import LightDeflection.Phase

noncomputable section
namespace LightDeflection
open LeanEinstein LeanEinstein.Stage2 LeanMetric LeanMetric.Interval
open Filter Topology

/-- Recover the actual Metric certificate and a mixed polarization, rather
than merely treating the larger quadratic root as a speed by definition. -/
theorem occupiedExterior (i : Site) (hi : i ≠ 0) :
    ∀ᶠ s : ℝ in 𝓝 0, Stage1.FreelyEvolves (1/19) (history s) ∧
      ∃ r p f, 0 < r ∧ 0 < p ∧ r = radius s (c19SliceKernel i) ∧
        p^2 = population s (c19SliceKernel i) (FlatClock.L c19SliceKernel i) ∧
        localIndex s i = F / f ∧
        LocalTensor.OpticalResult r p (r^2/361) (spatial (r^2/361) (p^2/361)) f ∧
        ∃ u v, u ≠ 0 ∧ v ≠ 0 ∧ eigen r p u v f := by
  let R := fun s => radius s (c19SliceKernel i)
  let P := fun s => population s (c19SliceKernel i) (FlatClock.L c19SliceKernel i)
  have lap : FlatClock.L c19SliceKernel i = 0 := by
    rw [show FlatClock.L c19SliceKernel i = _ from c19_slice_kernel_fundamental i,ite_eq_right hi]
  have cr : ContinuousAt R 0 := by unfold R radius; fun_prop
  have cp : ContinuousAt P 0 := by
    simp only [P,lap,population,mul_zero,zero_div,add_zero,w,radius]
    fun_prop
  have r0 : 0 < R 0 := by norm_num [R,radius]
  have p0 : 0 < P 0 := by
    have e : P 0 = bath := by simp [P,population,radius,K]
    rw [e]
    exact background_interior.1
  filter_upwards [point_histories,cr.eventually (lt_mem_nhds r0),
    cp.eventually (lt_mem_nhds p0)] with s hs hr hp
  have pos := Real.sqrt_pos.mpr hp
  refine ⟨hs.1,R s,Real.sqrt (P s),fast ((R s)^2/361) ((Real.sqrt (P s))^2/361),
    hr,pos,rfl,Real.sq_sqrt hp.le,?_,LocalTensor.opticalMetric hr.ne' pos.ne',
    occupiedMode hr.ne' pos.ne'⟩
  rw [Real.sq_sqrt hp.le]
  rfl

/-- Freezing the matter population changes the sign of the response
numerator. This is the wrong derivative for the point preparation. -/
theorem frozenControl :
    0 < F-1 ∧ F-1-15*(X-1)^4*F < 0 := by
  obtain ⟨hf,root,dg⟩ := data
  have h := (Ranging.exterior_sign reference.2.1 reference.1 hf root
    reference.2.2.2.2 dg).1.mpr (by norm_num [Ranging.test,X])
  rw [← dg]
  exact ⟨by linarith, mul_neg_of_pos_of_neg
    (Ranging.separation reference.2.1.le hf root) h⟩

/-- No deflection with zero source. -/
theorem noSource (b L : ℝ) : deriv (angle eta 0 b L) 0 = 0 := by
  rw [(angleRate _ _ _ _).deriv, Rays.exitHeading]
  simp

/-- Reflection reverses the signed angular coefficient. -/
theorem reflected (m b L : ℝ) :
    deriv (angle eta m (-b) L) 0 = -deriv (angle eta m b L) 0 := by
  rw [(angleRate _ _ _ _).deriv,(angleRate _ _ _ _).deriv,Rays.exitHeading,Rays.exitHeading]
  simp [div_neg]

/-- At identical clock calibration the attractive benchmark has opposite sign. -/
theorem benchmark {m b : ℝ} (hm : 0 < m) (hb : 0 < b) :
    -(4*m/b) < 0 ∧ 0 < -(2*eta*m/b) := by
  exact ⟨by simpa using (show 0 < 4*m/b by positivity),
    neg_pos.mpr (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by norm_num) outward) hm) hb)⟩

end LightDeflection
