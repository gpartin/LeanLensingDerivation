import LightDeflection.WakeReserve
import LightDeflection.WakeFade
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def convertedSum (n z N : ℕ) :=
  (∑ k ∈ Finset.range N, rowTotal transferWork n z (extent N z) k) -
    rowTotal pairReserve n z (extent N z) N

theorem trimWork (n z N : ℕ) (hz : 0 < z) :
    outerWork n z N = convertedSum n z N := by
  let L := extent N z
  have a (k : ℕ) :
      rowTotal jointWork n z L k = rowTotal transferWork n z L k -
        (rowTotal pairReserve n z L (k+1) - rowTotal pairReserve n z L k) := by
    unfold rowTotal
    simp_rw [release,Finset.sum_sub_distrib]
  have b : rowTotal pairReserve n z L 0 = 0 :=
    Finset.sum_eq_zero fun j _ => stillReserve n (z+j) (by omega)
  change (∑ k ∈ Finset.range N, rowTotal jointWork n z L k) = _
  simp_rw [a]
  rw [Finset.sum_sub_distrib,Finset.sum_range_sub,b,sub_zero]
  rfl

def smallerFlow (n z N : ℕ) :=
  min (netCut n N z) (∑ k ∈ Finset.range N, direct n k z)

theorem twoFlows (n z N : ℕ) (hn : 0 < n) (hz : 2 < z) :
    smallerFlow n z N = outerHold n z N -
      (convertedSum n z N + max 0 (other n N z)) := by
  rw [smallerFlow,directSum,outerBalance n z N hn hz,trimWork n z N (by omega)]
  rcases le_total 0 (other n N z) with h|h
  · rw [max_eq_right h,min_eq_right (sub_le_self _ h)]
    ring
  · rw [max_eq_left h,min_eq_left (by linarith only [h])]
    ring

theorem wakeMargin (n m N : ℕ) (hn : 0 < n) (hm : 2 ≤ m) (h : m < N) :
    2*Complex.normSq (valueAt n (N+1) (2*N)) ≤
    smallerFlow n (2*m) N + convertedSum n (2*m) N + max 0 (other n N (2*m)) := by
  have t := twoFlows n (2*m) N hn (by omega)
  rw [show (((2*m:ℕ):ℤ)) = 2*(m:ℤ) by omega] at t
  rw [t,add_assoc,sub_add_cancel]
  obtain ⟨a,b⟩ := behindBalance n (2*m) N hn (by omega)
  exact a.trans b

theorem failureCost (n m : ℕ) (hn : 0 < n) (hm : 2 ≤ m) (h : m ≤ 2*n)
    (bad : ¬passes 76 n (2*m)) :
    0 < convertedSum n (2*m) (76*n) + max 0 (other n (76*n) (2*m)) := by
  have s : smallerFlow n (2*m) (76*n) ≤ 0 := le_of_not_gt (fun t => bad (lt_min_iff.mp t))
  have a := wakeMargin n m (76*n) hn hm (by omega)
  linarith only [s,a,planeFirst n (76*n) hn]

end LightDeflection.Receiver
