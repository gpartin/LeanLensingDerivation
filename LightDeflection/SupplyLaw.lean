import LightDeflection.SupplyField
import LightDeflection.SupplySize
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def siteWork (n k z : ℕ) := jointWork (planeHistory n) k (axisCell z)
def stiffnessChange (n k z : ℕ) :=
  actionPair n (k+1) (k+1) k z - actionPair n k (k+1) k z
def savedWork (n k z : ℕ) := actionPair n k k (k+1) z

theorem actualWork (n k z : ℕ) :
    siteWork n k z = actionPair n (k+1) (k+1) k z - actionPair n (k+1) (k+1) (k+2) z := by
  rw [siteWork,jointWork,springArea,pairForm,pairForm]
  generalize depthLap (mixArea n (k+1) (k+1)) z = g
  have a : onC (planeHistory n (k+1)) (axisCell z) 0 =
      (↑(-loadC n (k+1) z):ℂ) * (planeHistory n (k+1)).chi (axisCell z) 0 := rfl
  have b : onP (planeHistory n (k+1)) (axisCell z) 0 =
      (↑(-loadP n (k+1) z):ℂ) * (planeHistory n (k+1)).psi (axisCell z) 0 := rfl
  have c (l : ℕ) (j : Fin 3) : (planeHistory n l).chi (axisCell z) j = (lineRun n l).chi z j := by
    simp [planeHistory,spread,axisDepth]
  have p (l : ℕ) (j : Fin 3) : (planeHistory n l).psi (axisCell z) j = (lineRun n l).psi z j := by
    simp [planeHistory,spread,axisDepth]
  simp only [a,b,dc,c,p,mixArea,axisP,axisC,transC,transP,valueAt]
  simp [dotR,Complex.mul_re,Complex.mul_im]
  ring

def strength (n k z : ℕ) := pairLength (stiffC n (k+1) (k+1) z) (stiffP n (k+1) (k+1) z)
def movement (n k z : ℕ) := pairLength (transC n (k+2) z - transC n k z)
  (transP n (k+2) z - transP n k z)
def variationSize (n k z : ℕ) := pairLength (stiffC n (k+1) (k+1) z - stiffC n k (k+1) z)
  (stiffP n (k+1) (k+1) z - stiffP n k (k+1) z)
def transverseSize (n k z : ℕ) := pairLength (transC n k z) (transP n k z)

theorem siteWorkBound (n k z : ℕ) :
    |siteWork n k z| ≤ strength n k z * movement n k z / 2 := by
  rw [actualWork,← abs_neg]
  unfold actionPair strength movement
  apply le_trans (le_of_eq _) (pairBound _ _ _ _)
  congr 1
  simp [dotR,Complex.mul_re]
  ring

theorem changeBound (n k z : ℕ) :
    |stiffnessChange n k z| ≤ variationSize n k z * transverseSize n k z / 2 := by
  unfold stiffnessChange actionPair variationSize transverseSize
  apply le_trans (le_of_eq _) (pairBound _ _ _ _)
  congr 1
  simp [dotR,Complex.mul_re]
  ring

end LightDeflection.Receiver
