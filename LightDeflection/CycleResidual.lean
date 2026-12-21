import LightDeflection.CyclePhase
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def carryC (n k z : ℕ) :=
  (loadC n k z : ℂ) * transC n (k+1) z +
    ((2/361:ℝ):ℂ) * star (axisP n k z) * depthLap (carriedArea n k) z
def carryP (n k z : ℕ) :=
  (loadP n k z : ℂ) * (star turnP * transP n (k+1) z) -
    ((2/361:ℝ):ℂ) * star (axisC n k z) * depthLap (carriedArea n k) z
def defectC (n k z : ℕ) := stiffC n (k+1) (k+1) z - carryC n k z
def defectP (n k z : ℕ) := stiffP n (k+1) (k+1) z - turnP * carryP n k z

theorem factorC (n k z : ℕ) :
    defectC n k z =
      ((loadC n (k+1) z - loadC n k z : ℝ):ℂ)*transC n (k+1) z +
      ((2/361:ℝ):ℂ)*(star (slipP n k z)*depthLap (mixArea n (k+1) (k+1)) z +
        star (axisP n k z)*star beta*depthLap (slipArea n k) z) := by
  rw [defectC,stiffC,carryC,slipP,star_sub,star_mul,← phaseLap,Complex.ofReal_sub]
  have b : star beta * beta = 1 := reference_rotors.2.1
  linear_combination ((2/361:ℝ):ℂ)*star (axisP n k z)*depthLap (carriedArea n k) z * b

theorem factorP (n k z : ℕ) :
    defectP n k z =
      ((loadP n (k+1) z - loadP n k z : ℝ):ℂ)*transP n (k+1) z -
      ((2/361:ℝ):ℂ)*(star (slipC n k z)*depthLap (mixArea n (k+1) (k+1)) z +
        star (axisC n k z)*star alpha*depthLap (slipArea n k) z) := by
  rw [defectP,stiffP,carryP,slipC,star_sub,star_mul,← phaseLap,Complex.ofReal_sub]
  have t : star turnP * turnP = 1 := turnUnit
  have b : turnP = beta*star alpha := rfl
  linear_combination -(loadP n k z:ℂ)*transP n (k+1) z * t +
    ((2/361:ℝ):ℂ)*star (axisC n k z)*depthLap (carriedArea n k) z * b

def residualWork (n k z : ℕ) :=
  (dotR (defectC n k z) (transC n k z) +
   dotR (defectP n k z) (turnP*transP n k z))/2

end LightDeflection.Receiver
