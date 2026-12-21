import LightDeflection.BudgetGuard
import LightDeflection.BudgetWave
noncomputable section
namespace LightDeflection.Receiver
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000
open LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LightDeflection.EntranceTiming
open LightDeflection.PulseSpeed

def upstreamCut (N : ℕ) : ℤ := -2*(N:ℤ)-3
def inputRate (e : ℝ) := 8*forwardCost e 1 + 2*forwardCost e 2

theorem incomingTone (n k : ℕ) (z : ℤ) (h : z + 2*(k:ℤ) ≤ 0) :
    valueAt n k z = tone (pitchStep n * z - k*stepAngle n) := by
  have t := (upstream n k (rep z) (by rw [repDepth]; exact h)).1.2
  have w := congrFun t 0
  change valueAt n k (depth (rep z)) = Wave.carrier (mode exampleLaunch)
    (waveAngle (pitchStep n) k (rep z)) 0 at w
  have g : waveAngle (pitchStep n) k (rep z) = pitchStep n * z - k*stepAngle n := by
    simp [waveAngle,stepAngle,LeanDirac.latticePhase,Fin.sum_univ_three,Wave.scale,
      Dynamic.direction,rep]
  rw [repDepth,g] at w
  exact w

theorem cleanPair (n k : ℕ) (z d : ℤ) (hd : 0 ≤ d) (h : z + 2*(k:ℤ)+4 ≤ 0) :
    pairFlow n k z (z-d) = forwardCost (pitchStep n) d := by
  let e := pitchStep n
  let t := stepAngle n
  let x := e*z - k*t
  have a := (tonePair e d x).2
  have b := (tonePair e d (x-t)).2
  change Modes.imbalance (tone x) (tone (x-t)) (tone (x-e*d)) (tone (x-e*d-t)) = _ at a
  change Modes.imbalance (tone (x-t)) (tone (x-t-t)) (tone (x-t-e*d)) (tone (x-t-e*d-t)) = _ at b
  rw [show x-t-e*d = x-e*d-t by ring] at b
  rw [pairFlow,squareCurrent,incomingTone n k z (by omega),
    incomingTone n (k+1) z (by omega),incomingTone n (k+2) z (by omega),
    incomingTone n k (z-d) (by omega),incomingTone n (k+1) (z-d) (by omega),
    incomingTone n (k+2) (z-d) (by omega)]
  have g := congrArg₂ (fun u v : ℝ => u+v) a b
  dsimp only [x,t,e] at g
  rw [← add_halves (forwardCost (pitchStep n) (d:ℝ))]
  push_cast
  ring_nf at g ⊢
  exact g

theorem cleanEntry (n N : ℕ) :
    netCut n N (upstreamCut N) = (N:ℝ) * inputRate (pitchStep n) := by
  have e (k : ℕ) (hk : k ∈ Finset.range N) :
      through n k (upstreamCut N) = inputRate (pitchStep n) := by
    have := Finset.mem_range.mp hk
    unfold through upstreamCut
    rw [cleanPair _ _ _ 1 (by norm_num) (by omega),cleanPair _ _ _ 2 (by norm_num) (by omega)]
    rw [show -2*(N:ℤ)-3-1 = (-2*(N:ℤ)-3+1)-2 by ring,
      cleanPair n k (-2*(N:ℤ)-3+1) 2 (by norm_num) (by omega)]
    push_cast
    unfold inputRate
    ring
  rw [netCut,Finset.sum_congr rfl e,Finset.sum_const,Finset.card_range,nsmul_eq_mul]

end LightDeflection.Receiver
