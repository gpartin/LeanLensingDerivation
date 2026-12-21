import LightDeflection.CycleStations
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

theorem cycleProduct (n m : ℕ) (hn : 0 < n) (hm : 2 ≤ m) (h : m ≤ 2*n) :
    pitchStep n * (protectedTrace n m (76*n))^2 ≤
      lateCost n m (76*n) * afterAt 76 n m := by
  have b := pow_le_pow_left₀ (show 0 ≤ protectedTrace n m (76*n) from le_trans (show 0 ≤ forcedTrace n m (76*n) from le_max_left ..) (le_max_left ..))
    (sharpenTrace n m (76*n) hn hm (by omega)) 2
  rw [sq_abs] at b
  rw [afterAt,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (b.trans (traceSquare ..))
    (by unfold pitchStep PulseSpeed.mesh; positivity)

def cycleFloor (n m : ℕ) :=
  pitchStep n * (protectedTrace n m (76*n))^2 / lateCost n m (76*n)

theorem cycleGuarantee (n m : ℕ) (hn : 0 < n) (hm : 2 ≤ m) (h : m ≤ 2*n) :
    cycleFloor n m ≤ afterAt 76 n m := by
  unfold cycleFloor
  rcases (lateCostNonneg n m (76*n)).eq_or_lt with e|e
  · rw [← e,div_zero,afterAt]
    exact mul_nonneg (by unfold pitchStep PulseSpeed.mesh; positivity)
      (Finset.sum_nonneg fun _ _ => add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
  · apply (div_le_iff₀ e).mpr
    rw [mul_comm (afterAt 76 n m)]
    exact cycleProduct n m hn hm h

theorem floorOrder (n m : ℕ) : supplyFloor n m ≤ cycleFloor n m := by
  unfold supplyFloor cycleFloor
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (show 0 ≤ forcedTrace n m (76*n) from le_max_left ..)
      (show forcedTrace n m (76*n) ≤ protectedTrace n m (76*n) from le_max_left ..) 2)
    (by unfold pitchStep PulseSpeed.mesh; positivity)) (lateCostNonneg ..)

end LightDeflection.Receiver
