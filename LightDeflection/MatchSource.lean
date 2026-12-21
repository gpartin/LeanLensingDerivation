import LightDeflection.MatchForce
import LightDeflection.MatchBand
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

/-- The actual on-site, area and spatial inputs in each channel. -/
def sourceBand (n z : ℕ) (c : Bool) (k : ℕ) :=
  let x := planeHistory n (k+1)
  let i := axisCell z
  if c then tunedC x i else tunedP x i

theorem nativeBand (n z : ℕ) (c : Bool) :
    axialInput n z c = sourceBand n z c := by
  funext k
  cases c
  · exact (nativeAxes n z k).2
  · exact (nativeAxes n z k).1

theorem coefficientExact (n z : ℕ) (c : Bool) {m N : ℕ} (h : m < N) (a : ℂ) :
    let w := if c then alpha else beta
    inPhase w (fun k => axialInput n z c k - (star w)^(k+1)*a) m N = 0 ↔
    a = coefficient w (sourceBand n z c) m N := by
  intro w
  have hw : unit w := by unfold w; split; exact reference_rotors.1; exact reference_rotors.2.1
  rw [nativeBand]
  exact removeMatched hw _ h _

theorem transverseRecurrence (n z : ℕ) :
    (fun k => chiDrive (planeHistory n (k+1)) (axisCell z)) =
      restoringInput alpha (fun k => transC n k z) ∧
    (fun k => psiDrive (planeHistory n (k+1)) (axisCell z)) =
      restoringInput beta (fun k => transP n k z) := by
  let q := planeHistory n
  let i := axisCell z
  have a (l : ℕ) : transC n l z = (q l).chi i 0 := by
    simp [q,i,transC,valueAt,planeHistory,spread,axisDepth]
  have b (l : ℕ) : transP n l z = (q l).psi i 0 := by
    simp [q,i,transP,planeHistory,spread,axisDepth]
  have e (k : ℕ) : q (k+2) = advance Wave.tick (q k) (q (k+1)) := forced (planeFree n) k
  constructor <;> funext k
  · simp only [restoringInput,a,e k,advance,advanceRow,(decompose (q (k+1)) i 0).1]
    unfold q i chiDrive residualKick
    ring
  · simp only [restoringInput,b,e k,advance,advanceRow,(decompose (q (k+1)) i 0).2]
    unfold q i psiDrive residualKick
    ring

end LightDeflection.Receiver
