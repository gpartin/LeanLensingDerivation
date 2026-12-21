import LightDeflection.WakeLink
import LightDeflection.WakeExterior
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def innerWake (n z k : ℕ) :=
  rowTotal jointEnergy n z (2*k-z) k

theorem behindBalance (n z k : ℕ) (hn : 0 < n) (h : z < 2*k) :
    2 * Complex.normSq (valueAt n (k+1) (2*k)) ≤ innerWake n z k ∧
    innerWake n z k ≤ outerHold n z k := by
  let f := fun j => jointEnergy (planeHistory n) k (axisCell (z+j))
  have a (j : ℕ) : 0 ≤ f j := jointNonneg ..
  have e : 2*Complex.normSq (valueAt n (k+1) (2*k)) ≤ f (2*k-1-z) := by
    unfold f
    rw [show z + (2*k-1-z) = 2*k-1 by omega]
    exact (behindFront n k hn (by omega)).trans (le_add_of_nonneg_right (motionNonneg ..))
  refine ⟨e.trans (Finset.single_le_sum (f:=f) (fun j _ => a j)
    (Finset.mem_range.mpr (by omega : 2*k-1-z < 2*k-z))),?_⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (by unfold extent; omega : 2*k-z ≤ extent k z)) (fun j _ _ => a j)

def storedSum (n m : ℕ) :=
  ∑ k ∈ Finset.Ico m (76*n), innerWake n (2*m) (k+1)

theorem storedPositive (n m : ℕ) (hn : 0 < n) (h : m ≤ 2*n) : 0 < storedSum n m := by
  apply Finset.sum_pos
  · intro k hk
    have u := (Finset.mem_Ico.mp hk).1
    exact lt_of_lt_of_le (mul_pos (by norm_num) (planeFirst n (k+1) hn))
      (behindBalance n (2*m) (k+1) hn (by omega)).1
  · exact ⟨m,Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩⟩

theorem wakeOverTime (n m : ℕ) (hn : 0 < n) (hm : 2 ≤ m) :
    storedSum n m ≤
      ∑ k ∈ Finset.Ico m (76*n), (netCut n (k+1) (2*m) + outerWork n (2*m) (k+1)) := by
  apply Finset.sum_le_sum
  intro k hk
  have u := (Finset.mem_Ico.mp hk).1
  have e := outerBalance n (2*m) (k+1) hn (by omega)
  rw [show (((2*m:ℕ):ℤ)) = 2*(m:ℤ) by omega] at e
  rw [e,sub_add_cancel]
  exact (behindBalance n (2*m) (k+1) hn (by omega)).2

end LightDeflection.Receiver
