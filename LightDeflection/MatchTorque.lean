import LightDeflection.MatchForce
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

/-- Live projection after accounting for acceleration of the axes themselves. -/
def springTurn (x : Q) (i : CubicSite) :=
  Dynamic.gain * (x.chi i 0 * star (Dynamic.lap x.chi i 2) -
    star (x.chi i 2) * Dynamic.lap x.chi i 0)

theorem liveCancellation (x : Q) (i : CubicSite) (hc : x.chi i 1 = 0) (hp : x.psi i 1 = 0) :
    along (x.chi i 2) (x.psi i 2) (chiDrive x i) (psiDrive x i) -
    along (tunedC x i) (tunedP x i) (x.chi i 0) (x.psi i 0) = springTurn x i := by
  unfold along
  rw [removeArea x i hc hp,projectedLoads]
  simp only [tunedC,tunedP,Dynamic.gain,star_mul,star_add,star_sub,star_pow,
    Complex.star_def,Complex.conj_ofReal,starRingEnd_self_apply,map_ofNat,springTurn]
  ring

def transverseForce (n z : ℕ) (c : Bool) (k : ℕ) :=
  let x := planeHistory n (k+1)
  let i := axisCell z
  if c then chiDrive x i else psiDrive x i

def springAt (n z k : ℕ) := springTurn (planeHistory n (k+1)) (axisCell z)

theorem liveProjection (n z k : ℕ) :
    along (axisC n (k+1) z) (axisP n (k+1) z)
        (transverseForce n z true k) (transverseForce n z false k) -
    along (axialInput n z true k) (axialInput n z false k)
        (transC n (k+1) z) (transP n (k+1) z) = springAt n z k := by
  let x := planeHistory n (k+1)
  let i := axisCell z
  have t := planarRun n (k+1) (depth i)
  obtain ⟨a,b⟩ := nativeAxes n z k
  rw [a,b]
  have e := liveCancellation x i t.1 t.2
  simpa only [transverseForce,ite_true,Bool.false_eq_true,ite_false,axisC,axisP,
    transC,transP,valueAt,springAt,x,i,planeHistory,spread,Function.comp_apply,axisDepth] using e

end LightDeflection.Receiver
