import LightDeflection.CycleSignal
import LightDeflection.CycleTest
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def detuneC (x : Q) : CubicSite → ℝ := fun i =>
  massA radius0 pop0 - (density (x.psi i)+3*(density (x.chi i)-361)^5/19^8)
def detuneP (x : Q) : CubicSite → ℝ := fun i =>
  massB radius0 pop0 - (density (x.chi i)+density (x.psi i))

def tunedC (x : Q) (i : CubicSite) :=
  (Wave.tick:ℂ)^2 * ((detuneC x i:ℂ)*x.chi i 2 -
    star (x.psi i 0)*areaScalar x i - 2 * Dynamic.lap x.chi i 2)
def tunedP (x : Q) (i : CubicSite) :=
  (Wave.tick:ℂ)^2 * ((detuneP x i:ℂ)*x.psi i 2 +
    star (x.chi i 0)*areaScalar x i)

theorem nativeAxes (n z k : ℕ) :
    axialInput n z true k = tunedC (planeHistory n (k+1)) (axisCell z) ∧
    axialInput n z false k = tunedP (planeHistory n (k+1)) (axisCell z) := by
  let x := planeHistory n (k+1)
  let i := axisCell z
  have t := planarRun n (k+1) (depth i)
  have u : x.chi i 1 = 0 := t.1
  have v : x.psi i 1 = 0 := t.2
  have a : axisC n (k+1) z = x.chi i 2 := by simp [x,i,axisC,planeHistory,spread,axisDepth]
  have b : axisP n (k+1) z = x.psi i 2 := by simp [x,i,axisP,planeHistory,spread,axisDepth]
  obtain ⟨_,_,_,_,_,_,c,d⟩ := reference_rotors
  have g : dt = Wave.tick := rfl
  simp only [axialInput,axisKick,a,b,c,d,g,ite_true,Bool.false_eq_true,ite_false]
  change _ = tunedC x i ∧ _ = tunedP x i
  unfold x i at *
  constructor <;> simp [kickC,kickP,adj,c3Add,c3ScaleReal,u,v,tunedC,tunedP,areaScalar,
    detuneC,detuneP] <;> ring

theorem projectedLoads (x : Q) (i : CubicSite) :
    freeSum x i = (Wave.tick:ℂ)^2 *
      (star (x.chi i 2)*((detuneC x i:ℂ)*x.chi i 0 - 2*Dynamic.lap x.chi i 0) +
       star (x.psi i 2)*((detuneP x i:ℂ)*x.psi i 0)) := by
  have e : bonds i (fun j => x.chi j 0) = -Dynamic.lap x.chi i 0 := by
    simp only [bonds,Dynamic.lap,scalarC19Laplacian,nb,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨_,_,_,_,_,_,c,d⟩ := reference_rotors
  rw [freeSum,residualKick,residualKick,e,c,d,show dt = Wave.tick by rfl]
  simp only [detuneC,detuneP,onC,onP]
  push_cast
  ring

end LightDeflection.Receiver
