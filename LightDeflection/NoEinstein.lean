import LightDeflection.Readout

/-! The fixed two-mode optical model cannot produce the Einstein coefficient.

This is a diagnostic theorem, not a claim about other observables or a revised
optical law.  It closes the current model before any upstream change is made.
-/
noncomputable section
namespace LightDeflection

theorem fastNotEinstein : -2*eta ≠ -4 := by
  intro h
  linarith [coefficient.1, coefficient.2]

theorem slowNotEinstein : -2*innerEta ≠ -4 := by
  intro h
  linarith [innerCoefficient.1, innerCoefficient.2]

theorem everyTwoModeMeanNotEinstein {w : ℝ} (hw : 0 ≤ w) (hu : w ≤ 1) :
    combined w ≠ -4 := by
  intro h
  have bounds := endpoints w hw hu
  linarith

end LightDeflection
