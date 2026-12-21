import LightDeflection.SupplySign
import LightDeflection.SupplyTrace
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def traceOffsets (n m N : ℕ) := other n N (2*m) + direct n m (2*m)
def forcedTrace (n m N : ℕ) :=
  max 0 (max (leastNet n (2*m) N - traceOffsets n m N)
      (traceOffsets n m N - mostNet n (2*m) N))

theorem forcedBound (n m N : ℕ) (hn : 0 < n) (hm : 2 ≤ m) (h : m < N) :
    forcedTrace n m N ≤ |lateTrace n m N| := by
  have a := crossingRange n (2*m) N hn (by omega)
  rw [show ((2*m:ℕ):ℤ) = 2*(m:ℤ) by omega] at a
  have e := traceSplit n m N hn h
  unfold forcedTrace traceOffsets
  refine max_le (abs_nonneg _) (max_le ?_ ?_)
  · apply le_trans _ (le_abs_self (lateTrace n m N))
    linarith only [a.1,e]
  · apply le_trans _ (neg_le_abs (lateTrace n m N))
    linarith only [a.2,e]

theorem intensityProduct (n m : ℕ) (hn : 0 < n) (hm : 2 ≤ m) (h : m ≤ 2*n) :
    pitchStep n * (forcedTrace n m (76*n))^2 ≤
      lateCost n m (76*n) * afterAt 76 n m := by
  have b := pow_le_pow_left₀ (show 0 ≤ forcedTrace n m (76*n) from le_max_left ..)
    (forcedBound n m (76*n) hn hm (by omega)) 2
  rw [sq_abs] at b
  rw [afterAt,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (b.trans (traceSquare ..))
    (by unfold pitchStep PulseSpeed.mesh; positivity)

def supplyFloor (n m : ℕ) :=
  pitchStep n * (forcedTrace n m (76*n))^2 / lateCost n m (76*n)

theorem laterGuarantee (n m : ℕ) (hn : 0 < n) (hm : 2 ≤ m) (h : m ≤ 2*n) :
    supplyFloor n m ≤ afterAt 76 n m := by
  unfold supplyFloor
  rcases (lateCostNonneg n m (76*n)).eq_or_lt with e|e
  · rw [← e,div_zero,afterAt]
    exact mul_nonneg (by unfold pitchStep PulseSpeed.mesh; positivity)
      (Finset.sum_nonneg fun _ _ => add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
  · apply (div_le_iff₀ e).mpr
    rw [mul_comm (afterAt 76 n m)]
    exact intensityProduct n m hn hm h

end LightDeflection.Receiver
