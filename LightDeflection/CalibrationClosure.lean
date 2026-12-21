import LightDeflection.Device

/-! Final calibration test against the actual action-derived local metric. -/
noncomputable section
namespace LightDeflection

def reciprocalCalibration (r : ℝ → ℝ) : Prop :=
  r 0 = 1 ∧ HasDerivAt r 2 0

theorem reciprocalCalibrationRequired :
    reciprocalCalibration (fun d : ℝ => 1/(1-d)^2) := by
  constructor
  · norm_num
  · have h := ((hasDerivAt_const (0:ℝ) (1:ℝ)).sub
      (hasDerivAt_id' (0:ℝ))).pow 2
    have hi := (hasDerivAt_const (0:ℝ) (1:ℝ)).div h (by norm_num)
    change HasDerivAt (fun d : ℝ => 1 / (1-d)^2) 2 0
    convert hi using 1
    norm_num [one_div]

theorem outerActionCannotCloseCalibration :
    ¬ reciprocalCalibration actionDeviceRulerSq := by
  intro h
  exact actionDeviceNotReciprocal h.2

/-! This is the formal disposition of blocker 1. With the action and its
outer characteristic held fixed, the required reciprocal ruler response is
inconsistent with the derived same-stuff radar response. -/
theorem fixedActionCannotSupplyReciprocalRuler :
    ¬ (HasDerivAt actionDeviceRulerSq 2 0 ∧
      HasDerivAt actionSpeedSq (-4) 0) := by
  intro h
  exact actionDeviceNotReciprocal h.1

theorem blockerOneRequiresUpstreamChange :
    HasDerivAt actionDeviceRulerSq 2 0 → False := by
  intro h
  exact actionDeviceNotReciprocal h

theorem calibrationClosure :
    reciprocalCalibration (fun d : ℝ => 1/(1-d)^2) ∧
    ¬ reciprocalCalibration actionDeviceRulerSq := by
  exact ⟨reciprocalCalibrationRequired, outerActionCannotCloseCalibration⟩

end LightDeflection
