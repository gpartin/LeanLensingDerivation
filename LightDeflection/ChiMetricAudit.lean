import LightDeflection.CalibrationClosure
import LeanMetric.LocalTensor

/-! The exact upstream target for a χ-calibrated inhabitant metric.

This separates the desired operational metric from the existing
outer-characteristic metric. The action must prove the χ-null equation
explicitly; it is not hidden in a definition. -/
noncomputable section
namespace LightDeflection
open LeanMetric LeanMetric.LocalTensor LeanMetric.Interval

def chiMetric (x : ℝ) : Tensor :=
  Matrix.diagonal (fun i => if i = 0 then -x else x⁻¹)

/- The ambient metric can be rewritten in inhabitant spatial units.  The
spatial basis factor is the exact factor needed to turn x/f into 1/x. -/
def inhabitantSpatialBasis (x f : ℝ) := Real.sqrt f / x

/- Continuous operational calibration: the ambient radar ruler reads x/f per
coordinate distance, while the χ-calibrated inhabitant unit is required to
read the reciprocal clock square 1/x. Their ratio determines the spatial
basis conversion. -/
def ambientRadarUnitSq (x f : ℝ) := x/f
def chiCalibratedUnitSq (x : ℝ) := (chiMetric x) 1 1
def chiSpatialBasisSq (x f : ℝ) :=
  chiCalibratedUnitSq x / ambientRadarUnitSq x f

theorem chiCalibratedUnitSq_law {x : ℝ} :
    chiCalibratedUnitSq x = x⁻¹ := by
  simp [chiCalibratedUnitSq, chiMetric]

theorem chiSpatialBasisSq_law {x f : ℝ} (hx : 0 < x) (hf : 0 < f) :
    chiSpatialBasisSq x f = f/x^2 := by
  unfold chiSpatialBasisSq ambientRadarUnitSq
  rw [chiCalibratedUnitSq_law]
  field_simp

theorem inhabitantSpatialBasisSq {x f : ℝ} (hx : 0 < x) (hf : 0 < f) :
    inhabitantSpatialBasis x f ^ 2 = chiSpatialBasisSq x f := by
  rw [chiSpatialBasisSq_law hx hf]
  simp [inhabitantSpatialBasis, div_pow, Real.sq_sqrt hf.le]

def inhabitantMetricFromAction (x f : ℝ) : Tensor :=
  Matrix.diagonal (fun i =>
    if i = 0 then -x else (x/f) * inhabitantSpatialBasis x f ^ 2)

theorem inhabitantSpatialCoefficient {x f : ℝ}
    (hx : 0 < x) (hf : 0 < f) :
    (x/f) * inhabitantSpatialBasis x f ^ 2 = x⁻¹ := by
  simp [inhabitantSpatialBasis, div_pow, Real.sq_sqrt hf.le]
  field_simp

theorem ambientMetricToInhabitantMetric {x f : ℝ}
    (hx : 0 < x) (hf : 0 < f) :
    inhabitantMetricFromAction x f = chiMetric x := by
  funext i j
  by_cases hi : i = j
  · subst i
    by_cases h0 : j = 0
    · subst j
      simp [inhabitantMetricFromAction, chiMetric]
    · simp [inhabitantMetricFromAction, chiMetric, h0,
        inhabitantSpatialCoefficient hx hf]
  · simp [inhabitantMetricFromAction, chiMetric, hi]

theorem observerFrameClosesReciprocalCalibration {x f : ℝ}
    (hx : 0 < x) (hf : 0 < f) :
    (inhabitantMetricFromAction x f) 1 1 = chiCalibratedUnitSq x := by
  rw [ambientMetricToInhabitantMetric hx hf]
  simp [chiMetric, chiCalibratedUnitSq]

/- A χ-only unit conversion cannot normalize two distinct ψ-dependent modes.
If the same spatial basis b(x) made both x/f and x/g become 1/x, then f=g. -/
theorem chiOnlyBasisCannotNormalizeDistinctModes {x f g b : ℝ}
    (hx : 0 < x) (hf : 0 < f) (hg : 0 < g) (hfg : f ≠ g)
    (hfitted : (x/f) * b^2 = x⁻¹)
    (hgitted : (x/g) * b^2 = x⁻¹) : False := by
  have hfx : f = x^2*b^2 := by
    field_simp [hx.ne', hf.ne'] at hfitted
    nlinarith
  have hgx : g = x^2*b^2 := by
    field_simp [hx.ne', hg.ne'] at hgitted
    nlinarith
  exact hfg (hfx.trans hgx.symm)

theorem chiMetric_form {x : ℝ} (t u v w : ℝ) :
    form (chiMetric x) t u v w =
      -x*t^2 + x⁻¹*(u^2+v^2+w^2) := by
  norm_num [chiMetric, form, Matrix.diagonal_apply]
  ring

theorem chiMetric_null_iff {x : ℝ} (hx : 0 < x) (t u v w : ℝ) :
    form (chiMetric x) t u v w = 0 ↔
      u^2+v^2+w^2 = x^2*t^2 := by
  rw [chiMetric_form]
  constructor
  · intro h
    field_simp at h
    nlinarith
  · intro h
    rw [h]
    field_simp
    ring

theorem chiMetric_required_null_speed {x : ℝ} (hx : 0 < x) :
    form (chiMetric x) 1 x 0 0 = 0 := by
  apply (chiMetric_null_iff hx 1 x 0 0).2
  ring

/- The existing action-derived outer cone has already been differentiated in
`RulerResponse`. This states the failed bridge in the new metric language. -/
theorem action_outer_cone_not_chi_metric :
    ¬ HasDerivAt actionSpeedSq (-4) 0 := by
  exact actionConeNotChiRadar

theorem outer_root_not_required_speed {x z : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hz : 0 < z) :
    fast x z ≠ x^2 := by
  intro h
  have hf := (fast_law (x := x) (z := z) hz).1
  have hs : x^2 < 1 := by nlinarith
  linarith

theorem action_radar_not_chi_metric :
    ¬ HasDerivAt actionDeviceRulerSq 2 0 := by
  exact actionDeviceNotReciprocal

end LightDeflection
