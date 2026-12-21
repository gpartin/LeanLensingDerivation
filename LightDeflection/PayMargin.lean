import LightDeflection.PayLinks
import LightDeflection.PayReading
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def springFloor (n z N : ℕ) := (343*exteriorPay n z N + 18*exteriorTaken n z N)/361

theorem floorThrough (n z N : ℕ) (hn : 0 < n) (hz : 2 < z) :
    springFloor n z N ≤ netCut n N z := by
  unfold springFloor
  linarith only [springLower n z N hn hz]

theorem lowerDirection (n m : ℕ) (hn : 0 < n) (hm : 2 ≤ m)
    (h : max 0 (other n (76*n) (2*m)) < springFloor n (2*m) (76*n)) :
    passes 76 n (2*m) := by
  have e := floorThrough n (2*m) (76*n) hn (by omega)
  rw [show ((2*m:ℕ):ℤ) = 2*(m:ℤ) by omega] at e
  rw [passes,directSum,sub_pos]
  exact max_lt_iff.mp (h.trans_le e)

theorem adverseSupply (n m : ℕ) (hn : 0 < n) (hm : 2 ≤ m)
    (bad : ¬ passes 76 n (2*m)) :
    343 * exteriorPay n (2*m) (76*n) ≤
    18 * outerWork n (2*m) (76*n) + 361 * max 0 (other n (76*n) (2*m)) := by
  have a := le_of_not_gt (mt (lowerDirection n m hn hm) bad)
  rw [springFloor,exteriorTaken,show absorbedPart _ _ _ - suppliedPart _ _ _ = -(suppliedPart _ _ _ - absorbedPart _ _ _) from (neg_sub ..).symm, (parts ..).2] at a
  linarith only [a]

theorem supplyRatio (n z N : ℕ) (hn : 0 < n) (hz : 2 < z)
    (h : outerWork n z N ≤ 19 * exteriorPay n z N) :
    exteriorPay n z N / 361 ≤ netCut n N z := by
  have e := springLower n z N hn hz
  rw [exteriorTaken,show absorbedPart _ _ _ - suppliedPart _ _ _ = -(suppliedPart _ _ _ - absorbedPart _ _ _) from (neg_sub ..).symm,(parts ..).2] at e
  linarith only [e,h]

def lateMargin (n m N : ℕ) := springFloor n (2*m) N - traceOffsets n m N

theorem lateMarginBound (n m N : ℕ) (hn : 0 < n) (hm : 2 ≤ m) (h : m < N) :
    lateMargin n m N ≤ lateTrace n m N := by
  have e := floorThrough n (2*m) N hn (by omega)
  rw [show ((2*m:ℕ):ℤ) = 2*(m:ℤ) by omega] at e
  rw [lateMargin,traceOffsets,traceSplit n m N hn h]
  linarith only [e]

theorem enoughBoth (n m : ℕ) (hn : 0 < n) (hm : 2 ≤ m) (r : m ≤ 2*n)
    (h : max 0 (other n (76*n) (2*m)) < springFloor n (2*m) (76*n)) :
    passes 76 n (2*m) ∧
    pitchStep n * (max 0 (lateMargin n m (76*n)))^2 ≤
      lateCost n m (76*n) * afterAt 76 n m := by
  refine ⟨lowerDirection n m hn hm h,?_⟩
  have u := (lateMarginBound n m (76*n) hn hm (by omega)).trans (le_abs_self _)
  have w := pow_le_pow_left₀ (le_max_left (0:ℝ) _) (max_le (abs_nonneg _) u) 2
  rw [sq_abs] at w
  rw [afterAt,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (w.trans (traceSquare ..))
    (by unfold pitchStep PulseSpeed.mesh; positivity)

end LightDeflection.Receiver
