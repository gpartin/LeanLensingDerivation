import LightDeflection.WakeExterior
import LightDeflection.WakeImpulse
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def matterLoad (q : History) (k : ℕ) (i : CubicSite) :=
  density ((q k).chi i) + density ((q k).psi i)
def matterOverlap (q : History) (k : ℕ) (i : CubicSite) :=
  dotR ((q k).psi i 0) ((q (k+1)).psi i 0)/2
def pairReserve (q : History) (k : ℕ) (i : CubicSite) :=
  reserve q k i + matterLoad q k i * matterOverlap q k i

def crossMove (q : History) (k : ℕ) (i : CubicSite) :=
  let x := q (k+1)
  crossPart (x.chi i 2) (x.psi i 2) (dc q k i 0)
    ((q (k+2)).psi i 0 - (q k).psi i 0)

def transferWork (q : History) (k : ℕ) (i : CubicSite) :=
  shiftWork q k i + (matterLoad q (k+1) i - matterLoad q k i)*matterOverlap q k i +
    dotR (areaScalar (q (k+1)) i) (crossMove q k i)/2

theorem oscillatorWork (s t : ℝ) (a b c : ℂ) :
    dotR ((↑(-t):ℂ)*b) (c-a)/2 =
    (t-s)*(dotR a b/2) - (t*(dotR b c/2)-s*(dotR a b/2)) := by
  simp [dotR,Complex.mul_re,Complex.mul_im]
  ring

theorem release (q : History) (k : ℕ) (i : CubicSite) :
    jointWork q k i = transferWork q k i - (pairReserve q (k+1) i - pairReserve q k i) := by
  have c := oscillatorWork (loading q k i) (loading q (k+1) i)
    ((q k).chi i 0) ((q (k+1)).chi i 0) ((q (k+2)).chi i 0)
  have p := oscillatorWork (matterLoad q k i) (matterLoad q (k+1) i)
    ((q k).psi i 0) ((q (k+1)).psi i 0) ((q (k+2)).psi i 0)
  simp only [jointWork,transferWork,pairReserve,reserve,shiftWork,overlap,matterOverlap,
    Carrier.amp,crossMove,crossPart,dc,onC,onP,loading,matterLoad] at *
  linarith only [c,p]

theorem stillReserve (n z : ℕ) (hz : 0 < z) :
    pairReserve (planeHistory n) 0 (axisCell z) = 0 := by
  let i := axisCell z
  have h : 0 < depth i := by rw [show depth i = (z:ℤ) from axisDepth _]; omega
  have c : Carrier.amp (planeHistory n) 0 i = 0 := (quietStart n _ h).1
  have p : (planeHistory n 0).psi i 0 = 0 := by
    change (slabInput n 0).psi (depth i) 0 = 0
    simpa only [slabInput,ite_eq_right (not_le.mpr h)] using (gravityAxial 0 0 0).2.2.1
  change pairReserve _ _ i = 0
  simp [pairReserve,reserve,overlap,matterOverlap,c,p,dotR]

end LightDeflection.Receiver
