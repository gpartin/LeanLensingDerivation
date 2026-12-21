import LightDeflection.AreaRemoval
import LightDeflection.CutArrival
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def planeHistory (n : ℕ) : History := fun k => spread (lineRun n k)

theorem planeFree (n : ℕ) : Stage1.FreelyEvolves Wave.tick (planeHistory n) := by
  have e : evolve Wave.tick (spread (slabInput n 0)) (spread (slabInput n 1)) = planeHistory n :=
    funext (exactOrbit _ _)
  rw [← e]
  exact free _ _ _

def areaScalar (x : Q) (i : CubicSite) : ℂ :=
  ((-2/361:ℝ):ℂ) * lap (W x) i 1

def springC (x : Q) (i : CubicSite) := onC x i 0 + 2*bonds i (fun j => x.chi j 0)

theorem areaPair (x : Q) (i : CubicSite) (hc : x.chi i 1 = 0) (hp : x.psi i 1 = 0) :
    kickC (x.psi i) (x.chi i) (lap (W x) i) (lap x.chi i) 0 =
      springC x i + star (x.psi i 2)*areaScalar x i ∧
    kickP (x.psi i) (x.chi i) (lap (W x) i) 0 =
      onP x i 0 - star (x.chi i 2)*areaScalar x i := by
  rw [Carrier.kickSplit]
  constructor <;> simp [Carrier.forcing,springC,areaScalar,adj,hp,hc,kickP,c3Add,c3ScaleReal,onP] <;> ring

def plainC (q : History) (k : ℕ) (i : CubicSite) :=
  2*(q (k+1)).chi i 0 - (q k).chi i 0 + (Wave.tick:ℂ)^2 * springC (q (k+1)) i
def plainP (q : History) (k : ℕ) (i : CubicSite) :=
  2*(q (k+1)).psi i 0 - (q k).psi i 0 + (Wave.tick:ℂ)^2 * onP (q (k+1)) i 0
def shiftArea (q : History) (k : ℕ) (i : CubicSite) :=
  (Wave.tick:ℂ)^2 * areaScalar (q (k+1)) i

theorem planeNext (n k : ℕ) (i : CubicSite) :
    let q := planeHistory n
    let x := q (k+1)
    (q (k+2)).chi i 0 = plainC q k i + star (x.psi i 2)*shiftArea q k i ∧
    (q (k+2)).psi i 0 = plainP q k i - star (x.chi i 2)*shiftArea q k i := by
  intro q x
  have v := planarRun n (k+1) (depth i)
  obtain ⟨a,b⟩ := areaPair x i v.1 v.2
  have f : q (k+2) = advance Wave.tick (q k) x := forced (planeFree n) k
  rw [f]
  simp only [advance,advanceRow,a,b,plainC,plainP,shiftArea]
  unfold x
  constructor <;> ring

end LightDeflection.Receiver
