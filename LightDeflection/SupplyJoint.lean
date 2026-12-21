import LightDeflection.SupplyLayers
import LightDeflection.SupplyIntensity
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def beyondStation (n m N : ℕ) :=
  returned n (2*m) N + stiffnessChange n (m+1) (2*m) +
    integralOn stiffnessChange n (2*m+1) N

def remainderAt (n m N : ℕ) :=
  outerHold n (2*m) N - beyondStation n m N - traceOffsets n m N

theorem jointRemainder (n m N : ℕ) (hn : 0 < n) (hm : 2 ≤ m) (h : m+2 ≤ N) :
    remainderAt n m N = lateTrace n m N + stationDrift n m N := by
  have e := outerBalance n (2*m) N hn (by omega)
  rw [show ((2*m:ℕ):ℤ) = 2*(m:ℤ) by omega,workFormula n _ N hn (by omega),
    stationSplit n m N hn (by omega) h] at e
  rw [remainderAt,beyondStation,traceOffsets,traceSplit n m N hn (by omega),e]
  ring

theorem combineSquares {x y p f v : ℝ} (hp : 0 ≤ p) (hf : 0 ≤ f) (hv : 0 ≤ v)
    (hx : x^2 ≤ f*p) (hy : 4*y^2 ≤ v*p) :
    (x+y)^2 ≤ (Real.sqrt f + Real.sqrt v/2)^2 * p := by
  have a := Real.le_sqrt_of_sq_le (show |x|^2 ≤ f*p by rw [sq_abs]; exact hx)
  have b := Real.le_sqrt_of_sq_le (show (2*|y|)^2 ≤ v*p by rw [mul_pow,sq_abs]; linarith)
  rw [Real.sqrt_mul hf] at a
  rw [Real.sqrt_mul hv] at b
  have c : |x+y| ≤ (Real.sqrt f + Real.sqrt v/2)*Real.sqrt p := by
    linarith only [a,b,abs_add_le x y]
  have d := pow_le_pow_left₀ (abs_nonneg _) c 2
  rw [sq_abs,mul_pow,Real.sq_sqrt hp] at d
  exact d

def sensitivity (n m N : ℕ) :=
  Real.sqrt (lateCost n m N) + Real.sqrt (stationCost n m N)/2

theorem coupledReading (n m : ℕ) (hn : 0 < n) (hm : 2 ≤ m) (h : m ≤ 2*n) :
    pitchStep n * remainderAt n m (76*n)^2 ≤ sensitivity n m (76*n)^2 * afterAt 76 n m := by
  rw [jointRemainder n m _ hn hm (by omega),afterAt,mul_left_comm,sensitivity]
  apply mul_le_mul_of_nonneg_left _ (by unfold pitchStep PulseSpeed.mesh; positivity)
  apply combineSquares _ (lateCostNonneg ..) _ (traceSquare ..) (stationSquare ..)
  · exact Finset.sum_nonneg fun _ _ => add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _

end LightDeflection.Receiver
