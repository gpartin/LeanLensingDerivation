import LightDeflection.BodyCore
import LightDeflection.BodyCalibration
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

/-- A source derivative remains small for nearby preparations when
the joint response is C¹ and the limiting preparation is pinned. -/
theorem smallSlope {F : ℝ × ℝ → ℝ} (smooth : ContDiffAt ℝ 1 F 0)
    (flat : ∀ᶠ s : ℝ in 𝓝 0, F (0,s) = 0) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ d : ℝ, HasDerivAt (fun s => F (t,s)) d 0 ∧ |d| < a := by
  let dir : ℝ × ℝ := (0,1)
  let rate := fun x => fderiv ℝ F x dir
  have line (t : ℝ) (h : ContDiffAt ℝ 1 F (t,0)) :
      HasDerivAt (fun s => F (t,s)) (rate (t,0)) 0 :=
    (h.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const (0:ℝ) t).prodMk (hasDerivAt_id' (0:ℝ)))
  have z : rate 0 = 0 := (line 0 smooth).unique
    ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq flat)
  have c : ContinuousAt rate 0 :=
    (smooth.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have m : ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), |rate x| < a :=
    c.abs.eventually (gt_mem_nhds (by simpa [z] using ha))
  have t0 : Tendsto (fun t : ℝ => (t,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [t0.eventually (smooth.eventually (by simp)),t0.eventually m] with t h b
  exact ⟨_,line t h,b⟩

end LightDeflection.Matter
