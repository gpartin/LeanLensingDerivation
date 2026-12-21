import LightDeflection.SupplyBounds
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def leastNet (n z N : ℕ) := outerHold n z N - supplyLimit n z N
def mostNet (n z N : ℕ) := outerHold n z N + absorptionLimit n z N

theorem crossingRange (n z N : ℕ) (hn : 0 < n) (hz : 2 < z) :
    leastNet n z N ≤ netCut n N z ∧ netCut n N z ≤ mostNet n z N := by
  rw [outerBalance n z N hn hz,leastNet,mostNet]
  obtain ⟨l,u⟩ := workLimits n z N hn hz
  constructor <;> linarith only [l,u]

theorem smallerRange (n z N : ℕ) (hn : 0 < n) (hz : 2 < z) :
    leastNet n z N - max 0 (other n N z) ≤ smallerFlow n z N ∧
    smallerFlow n z N ≤ mostNet n z N - max 0 (other n N z) := by
  rw [twoFlows n z N hn hz,← trimWork n z N (by omega),leastNet,mostNet]
  obtain ⟨l,u⟩ := workLimits n z N hn hz
  constructor <;> linarith only [l,u]

theorem requiredDrift (n m : ℕ) (hn : 0 < n) (hm : 2 ≤ m)
    (fail : ¬ passes 76 n (2*m)) :
    outerHold n (2*m) (76*n) - returned n (2*m) (76*n) -
      max 0 (other n (76*n) (2*m)) ≤ driftCap n (2*m) (76*n) := by
  have s : smallerFlow n (2*m) (76*n) ≤ 0 := le_of_not_gt (fun t => fail (lt_min_iff.mp t))
  have h := (smallerRange n (2*m) (76*n) hn (by omega)).1
  rw [show ((2*m:ℕ):ℤ) = 2*(m:ℤ) by omega,leastNet,supplyLimit] at h
  have b := min_le_right (grossCap n (2*m) (76*n))
    (returned n (2*m) (76*n)+driftCap n (2*m) (76*n))
  linarith only [s,h,b]

theorem signsFromWork (n m : ℕ) (hn : 0 < n) (hm : 2 ≤ m)
    (h : max 0 (other n (76*n) (2*m)) < leastNet n (2*m) (76*n)) :
    passes 76 n (2*m) := by
  have t := (smallerRange n (2*m) (76*n) hn (by omega)).1
  rw [show ((2*m:ℕ):ℤ) = 2*(m:ℤ) by omega] at t
  exact lt_min_iff.mp (lt_of_lt_of_le (sub_pos.mpr h) t)

end LightDeflection.Receiver
