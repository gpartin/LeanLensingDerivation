import LightDeflection.BudgetWhole
import LightDeflection.Orientation
import LightDeflection.TwoPlanes
noncomputable section
namespace LightDeflection.Marker
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000
open LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LightDeflection.EntranceTiming
open LightDeflection.PulseSpeed LightDeflection.Receiver

def feedIn (n : ℕ) := netCut n (76*n) (upstreamCut (76*n))

theorem harmonicFlux (e d : ℝ) : forwardCost e d =
    2 * Real.sin (Wave.phaseStep Dynamic.direction e) * Real.sin (e*d) := by
  unfold forwardCost spreadCost Receiver.chord
  rw [mul_neg,show -(e*d) - Wave.phaseStep Dynamic.direction e =
    -(e*d + Wave.phaseStep Dynamic.direction e) by ring,Real.cos_neg,Real.cos_add,Real.cos_sub]
  ring

def incidentScale := 1824 * (Wave.tick * Wave.freq Dynamic.direction)

theorem scalePositive : 0 < incidentScale := by
  have f := freqPositive
  have h : 0 < Wave.freq Dynamic.direction := by linarith only [f]
  unfold incidentScale Wave.tick ApprovedLight.step
  positivity

theorem fluxScale (d : ℝ) : Tendsto
    (fun n : ℕ => (n:ℝ)^2 * forwardCost (pitchStep n) d) atTop
    (𝓝 (2*(Wave.tick * Wave.freq Dynamic.direction)*d)) := by
  have a : HasDerivAt (fun e => Real.sin (Wave.phaseStep Dynamic.direction e))
      (Wave.tick * Wave.freq Dynamic.direction) 0 := by
    simpa [Wave.step_zero] using! (Wave.phase_derivative Dynamic.direction).sin
  have b : HasDerivAt (fun e : ℝ => Real.sin (e*d)) d 0 := by
    simpa using! ((hasDerivAt_id' (0:ℝ)).mul_const d).sin
  have u := (Joint.slopeQuotient a (by simp [Wave.step_zero])).comp meshSmall
  have v := (Joint.slopeQuotient b (by simp)).comp meshSmall
  apply ((u.const_mul 2).mul v).congr
  intro n
  simp only [Function.comp_apply,harmonicFlux,pitchStep,mesh,div_inv_eq_mul]
  ring

theorem inputLimit :
    Tendsto (fun n : ℕ => (n:ℝ)*feedIn n) atTop (𝓝 incidentScale) := by
  have u := (((fluxScale 1).const_mul 8).add ((fluxScale 2).const_mul 2)).const_mul 76
  convert u.congr (fun n : ℕ => show 76 * (8*((n:ℝ)^2 * forwardCost (pitchStep n) 1) +
      2*((n:ℝ)^2 * forwardCost (pitchStep n) 2)) = (n:ℝ) * feedIn n by
    rw [feedIn,cleanEntry,inputRate]; push_cast; ring) using 2
  unfold incidentScale
  ring

theorem nonzeroInput : ∀ᶠ n in atTop, 0 < feedIn n := by
  filter_upwards [inputLimit.eventually_const_lt scalePositive] with n hn
  exact pos_of_mul_pos_right hn (by positivity)

end LightDeflection.Marker
