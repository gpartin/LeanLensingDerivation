import LightDeflection.WakeStore
import LightDeflection.WakeEdge
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def extent (N z : ℕ) := 2*N+3-z
def outerHold (n z N : ℕ) := rowTotal jointEnergy n z (extent N z) N
def outerWork (n z N : ℕ) :=
  ∑ k ∈ Finset.range N, rowTotal jointWork n z (extent N z) k

theorem outerBalance (n z N : ℕ) (hn : 0 < n) (hz : 2 < z) :
    netCut n N z = outerHold n z N - outerWork n z N := by
  let L := extent N z
  have a (k : ℕ) (hk : k ∈ Finset.range N) :
      rowTotal jointEnergy n z L (k+1) - rowTotal jointEnergy n z L k =
      rowTotal jointWork n z L k + through n k z := by
    rw [rowStep,emptyExit n N k hn (Finset.mem_range.mp hk) ((z:ℤ)+L)
      (by unfold L extent; omega),sub_zero]
  have b : rowTotal jointEnergy n z L 0 = 0 :=
    Finset.sum_eq_zero fun j _ => initialJoint n (z+j) (by omega)
  have t := Finset.sum_congr (show Finset.range N = Finset.range N from rfl) a
  rw [Finset.sum_range_sub,b,sub_zero,Finset.sum_add_distrib] at t
  change _ = rowTotal jointEnergy n z L N - ∑ k ∈ Finset.range N, rowTotal jointWork n z L k
  rw [t,add_comm,add_sub_cancel_right]
  rfl

theorem outerSigns (n m : ℕ) (hn : 0 < n) (hm : 2 ≤ m) :
    passes 76 n (2*m) ↔
      outerWork n (2*m) (76*n) + max 0 (other n (76*n) (2*m)) <
        outerHold n (2*m) (76*n) := by
  have e := outerBalance n (2*m) (76*n) hn (by omega)
  rw [show (((2*m:ℕ):ℤ)) = 2*(m:ℤ) by omega] at e
  rw [passes,directSum,e,add_max,max_lt_iff,add_zero]
  constructor
  · intro h
    constructor <;> linarith only [h.1,h.2]
  · intro h
    constructor <;> linarith only [h.1,h.2]

end LightDeflection.Receiver
