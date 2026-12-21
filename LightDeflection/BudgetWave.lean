import LightDeflection.JointLimit
import LightDeflection.FloorInterior
import LightDeflection.PulseRules
import LightDeflection.LinkSquares
import LightDeflection.TwoPlanes
noncomputable section
namespace LightDeflection.Receiver
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000
open LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LightDeflection.EntranceTiming
open LightDeflection.PulseSpeed

def tone (x : ℝ) := Wave.carrier (mode exampleLaunch) x 0
def chord (x : ℝ) := 2 - 2 * Real.cos x
def spreadCost (e d : ℝ) := chord (e*d - Wave.phaseStep Dynamic.direction e)
def storedCost (e d : ℝ) := (spreadCost e d + spreadCost e (-d))/4
def forwardCost (e d : ℝ) := (spreadCost e (-d) - spreadCost e d)/2

theorem toneUnit (x : ℝ) : Complex.normSq (tone x) = 1 := by
  simp [tone,Wave.carrier,Wave.profile,Wave.tangent,mode,exampleLaunch,Complex.normSq_apply]
  linear_combination Real.sin_sq_add_cos_sq x

theorem toneDiff (x y : ℝ) : Complex.normSq (tone x - tone y) = chord (x-y) := by
  simp [tone,Wave.carrier,Wave.profile,Wave.tangent,mode,exampleLaunch,Complex.normSq_apply,
    chord,Real.cos_sub]
  linear_combination Real.sin_sq_add_cos_sq x + Real.sin_sq_add_cos_sq y

theorem costZero (d : ℝ) : spreadCost 0 d = 0 := by
  simp [spreadCost,chord,Wave.step_zero]

theorem costFlat (d : ℝ) : HasDerivAt (fun e => spreadCost e d) 0 0 := by
  have x := (((hasDerivAt_id' (0:ℝ)).mul_const d).sub (Wave.phase_derivative Dynamic.direction)).cos
  simpa [spreadCost,chord,Wave.step_zero] using!
    ((hasDerivAt_const (0:ℝ) (2:ℝ)).sub (x.const_mul 2))

theorem costFade (d : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ) * spreadCost (pitchStep n) d) atTop (𝓝 0) := by
  have h := (Joint.slopeQuotient (costFlat d) (costZero d)).comp meshSmall
  simpa [Function.comp_def,pitchStep,mesh,div_inv_eq_mul,mul_comm] using h

theorem tonePair (e d x : ℝ) :
    let t := Wave.phaseStep Dynamic.direction e
    let u := tone x
    let v := tone (x-t)
    let a := tone (x-e*d)
    let b := tone (x-e*d-t)
    Carrier.linkEnergy u v a b = storedCost e d ∧
      Modes.imbalance u v a b = forwardCost e d / 2 := by
  dsimp only
  simp only [Carrier.linkEnergy,Modes.imbalance,toneDiff,storedCost,forwardCost,spreadCost]
  rw [show ∀ t : ℝ, chord (x-e*d-(x-t)) = chord (e*d-t) by
    intro t; rw [show x-e*d-(x-t) = -(e*d-t) by ring]; simp only [chord,Real.cos_neg]]
  rw [show ∀ t : ℝ, x-e*d-t-x = e*(-d)-t by intro t; ring]
  constructor <;> ring

end LightDeflection.Receiver
