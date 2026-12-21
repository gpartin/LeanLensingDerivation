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

def signal (n : ℕ) (rev : Bool) := if rev then backwards 0 (clean n) else clean n

/-- Only the incident spatial phase reverses. The window, splice, gravity
history, and direction of time stay fixed in the comparison. -/
def sample (n : ℕ) (rev : Bool) (s : ℝ) :=
  releaseWave (signal n rev) (aperture 76 n) 0 s

theorem forwardSample (n : ℕ) : sample n false 0 = (testShot 76 n).run := rfl

theorem sampleFree (n : ℕ) (rev : Bool) (s : ℝ) :
    Stage1.FreelyEvolves Wave.tick (sample n rev s) := free _ _ _

def phase (n : ℕ) (i : CubicSite) := pitchStep n * (depth i:ℝ)

theorem signalAt (n k : ℕ) (rev : Bool) (i : CubicSite) :
    (signal n rev k).chi i = Wave.carrier (mode exampleLaunch)
      ((if rev then -phase n i else phase n i) - k*stepAngle n) := by
  have e (j) : (clean n k).chi j = Wave.carrier (mode exampleLaunch)
      (phase n j - k*stepAngle n) := by
    change Wave.carrier (mode exampleLaunch) (waveAngle (pitchStep n) k j) = _
    congr 1
    simp [waveAngle,phase,stepAngle,LeanDirac.latticePhase,Fin.sum_univ_three,Wave.scale,
      Dynamic.direction,depth,mul_add]
  have g : phase n (invertAt 0 i) = -phase n i := by
    simp [phase,depth,invertAt]
    ring
  cases rev
  · exact e i
  · simpa only [g,ite_true] using! e (invertAt 0 i)

theorem initialAmp (n k : ℕ) (hk : k = 0 ∨ k = 1) (rev : Bool) (s : ℝ) (i : CubicSite) :
    Carrier.amp (sample n rev s) k i =
      if depth i ≤ 0 ∧ i ∈ aperture 76 n then
        Receiver.tone ((if rev then -phase n i else phase n i) - k*stepAngle n) else 0 := by
  rcases hk with rfl | rfl <;> by_cases h : depth i ≤ 0 <;>
    simp [Carrier.amp,sample,releaseWave,cross,evolve,Dynamic.join,h,
      truncateWave,signalAt,Receiver.tone,vacuum,(gravityAxial s _ i).1]
  all_goals split <;> rfl

end LightDeflection.Marker
