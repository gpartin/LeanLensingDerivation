import LightDeflection.PayExterior
import LightDeflection.PaySplit
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def linkChange (n z N : ℕ) := outerHold n z N - exteriorMotion n z N

theorem workAcross (n z N : ℕ) (hn : 0 < n) (hz : 2 < z) :
    netCut n N z = exteriorPay n z N + linkChange n z N := by
  rw [outerBalance _ _ _ hn hz,linkChange,← regionBalance _ _ _ hn (by omega),
    exteriorTaken,← (parts n z N).2]
  ring

theorem workDirect (n z N : ℕ) (hn : 0 < n) (hz : 0 < z) :
    (∑ k ∈ Finset.range N, direct n k z) =
      motionAt n z N + takenTo n z N + exportTo n z N - contactTerm n N z := by
  rw [directTrace,incomingSplit,edgeDebit,startQuiet _ _ (by omega),sub_zero,
    ← payPrefix _ _ _ hn hz,springTo]
  ring

theorem workTests (n m : ℕ) (hn : 0 < n) (hm : 2 ≤ m) :
    passes 76 n (2*m) ↔
      -linkChange n (2*m) (76*n) < exteriorPay n (2*m) (76*n) ∧
      contactTerm n (76*n) (2*m) <
        motionAt n (2*m) (76*n) + takenTo n (2*m) (76*n) + exportTo n (2*m) (76*n) := by
  have a := workDirect n (2*m) (76*n) hn (by omega)
  have b := workAcross n (2*m) (76*n) hn (by omega)
  rw [show ((2*m:ℕ):ℤ) = 2*(m:ℤ) by omega] at a b
  rw [passes,a,b,sub_pos]
  exact and_congr (by constructor <;> intro u <;> linarith only [u]) Iff.rfl

theorem takebackHelps (n m : ℕ) (hn : 0 < n) (hm : 2 ≤ m) (r : m ≤ 2*n)
    (h : max 0 (other n (76*n) (2*m)) ≤ exteriorTaken n (2*m) (76*n)) :
    passes 76 n (2*m) := by
  rw [outerSigns n m hn hm]
  have q := (behindBalance n (2*m) (76*n) hn (by omega)).1.trans
    (behindBalance n (2*m) (76*n) hn (by omega)).2
  have v := mul_pos (by norm_num : (0:ℝ)<2) (planeFirst n (76*n) hn)
  unfold exteriorTaken at h
  rw [← (parts n (2*m) (76*n)).2]
  linarith only [q,v,h]

end LightDeflection.Receiver
