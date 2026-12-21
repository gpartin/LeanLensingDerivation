import LightDeflection.WakeBudget
import LightDeflection.WakeBound
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def transC (n k : ℕ) (z : ℤ) := valueAt n k z
def transP (n k : ℕ) (z : ℤ) := (lineRun n k).psi z 0
def axisC (n k : ℕ) (z : ℤ) := (lineRun n k).chi z 2
def axisP (n k : ℕ) (z : ℤ) := (lineRun n k).psi z 2

def mixArea (n k l : ℕ) (z : ℤ) :=
  transC n l z * axisP n k z - axisC n k z * transP n l z

def depthLap (a : ℤ → ℂ) (z : ℤ) :=
  18*a z - 8*(a (z-1)+a (z+1)) - (a (z-2)+a (z+2))

theorem springArea (n k z : ℕ) :
    areaScalar (planeHistory n k) (axisCell z) =
      ((-2/361:ℝ):ℂ) * depthLap (mixArea n k k) z := by
  let a := fun j => wedge ((lineRun n k).chi j) ((lineRun n k).psi j)
  have h : W (planeHistory n k) = a ∘ depth := rfl
  rw [areaScalar,h,compress,axisDepth]
  rfl

def loadC (n k z : ℕ) := loading (planeHistory n) k (axisCell z)
def loadP (n k z : ℕ) := matterLoad (planeHistory n) k (axisCell z)

def stiffC (n k l z : ℕ) :=
  (loadC n k z : ℂ) * transC n l z +
    ((2/361:ℝ):ℂ) * star (axisP n k z) * depthLap (mixArea n k l) z
def stiffP (n k l z : ℕ) :=
  (loadP n k z : ℂ) * transP n l z -
    ((2/361:ℝ):ℂ) * star (axisC n k z) * depthLap (mixArea n k l) z

def actionPair (n k l j z : ℕ) :=
  (dotR (stiffC n k l z) (transC n j z) + dotR (stiffP n k l z) (transP n j z))/2

theorem pairForm (n k l j z : ℕ) :
    actionPair n k l j z =
    ((loadC n k z)*dotR (transC n l z) (transC n j z) +
     (loadP n k z)*dotR (transP n l z) (transP n j z))/2 +
    dotR (depthLap (mixArea n k l) z) (mixArea n k j z)/361 := by
  unfold actionPair stiffC stiffP
  generalize depthLap (mixArea n k l) z = g
  simp [mixArea,dotR,Complex.mul_re,Complex.mul_im]
  ring

end LightDeflection.Receiver
