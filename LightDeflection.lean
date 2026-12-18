import LightDeflection.TailPersistence
import LightDeflection.WeakResponse
import LightDeflection.GlobalDecision
import LightDeflection.DriveRemainder
import LightDeflection.TransportSplit
import LightDeflection.ForceReversal
import LightDeflection.ImpulseSign
import LightDeflection.PairScope
import LightDeflection.ModalFlux
import LightDeflection.CarrierEscape
import LightDeflection.CarrierHeading
import LightDeflection.PassageBlock
import LightDeflection.SignedPassage
import LightDeflection.ApertureMargin
import LightDeflection.ReserveFailure
import LightDeflection.RowFloor
import LightDeflection.SignedTail
import LightDeflection.PulsePower
import LightDeflection.DrivePassage
import LightDeflection.LinkBarrier
import LightDeflection.MirrorChecks
import LightDeflection.ScreenThreshold
import LightDeflection.OutwardRate
import LightDeflection.ForwardLimit
import LightDeflection.BrightPlane
import LightDeflection.FrontSigns
import LightDeflection.FlightReturn
import LightDeflection.FlightScale
import LightDeflection.InteractionFloor
import LightDeflection.Switching
import LightDeflection.WeakPassage
import LightDeflection.AllSites
import LightDeflection.NoLimit
import LightDeflection.ExitBalance
import LightDeflection.Survival
import LightDeflection.Matched
import LightDeflection.Margin
import LightDeflection.Surface
import LightDeflection.Inference
import LightDeflection.Calibration
import LightDeflection.Projection
import LightDeflection.ResponseEdge
import LightDeflection.Lensing
import LightDeflection.Controls
import LightDeflection.Optics
import LightDeflection.Bundle

noncomputable section
namespace LightDeflection
open LeanEinstein LeanEinstein.Stage2 Filter Topology LeanMetric.Rays
open scoped LeanEinstein.Stage2

/-- The background clock, not a fitted mass parameter, calibrates the phase.
This is a derivative in source strength followed by a distant-endpoint limit.
No assertion of native packet convergence is included. -/
theorem pointDeflection (n : ℕ) {b L : ℝ} (hb : 0 < b) (hl : 0 < L) :
    HasDerivAt (fun s => nativeEnergy (history s n) (history s (n+1)) 0)
      (12*D/χref) 0 ∧
    (∀ z : ℝ, ∀ a : ℕ → ℝ, ∀ i : ℕ → Site,
      (∀ j, 0 < a j) → Tendsto a atTop (𝓝 0) →
      Tendsto (fun j => a j*latticeRadius (i j)) atTop (𝓝 (dist b z)) →
      Tendsto (fun j => deriv (fun s => localIndex (s/a j) (i j)) 0)
        atTop (𝓝 (2*eta*(mu/dist b z)))) ∧
    (∀ z s, HasDerivAt (fun x => phase mu b L x s) (longitudinal mu b z s) z ∧
      HasDerivAt (fun y => phase mu y L z s) (transverse mu b L z s) b) ∧
    (∀ z, defect mu b L z 0 = 0 ∧ HasDerivAt (defect mu b L z) 0 0) ∧
    (∀ s, transverse mu b L (-L) s = 0) ∧
    0 < deriv (angle eta mu b L) 0 ∧
    Tendsto (fun t => deriv (angle eta mu b t) 0) atTop (𝓝 (-(2*eta*mu/b))) ∧
    0.02975 < -2*eta ∧ -2*eta < 0.02976 := by
  refine ⟨?_,fun z a i ha mesh sep => opticalLimit n a i ha mesh (dist_pos hb z) sep,
    fun z s => phaseGradient hb mu L z s, firstOrder mu b L, ?_,
    outwardAngle mu_pos hb hl,distant eta mu b,coefficient⟩
  · simpa using (measured_point_response n).1 0
  · intro s
    rw [transverse,(incoming eta mu b L).2,mul_zero]

end LightDeflection
