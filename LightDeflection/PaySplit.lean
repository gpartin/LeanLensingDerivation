import LightDeflection.PayLaw
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

/-- Work by the two layers at greater depth. The shallower layers give aligned. -/
def farPush (n k : ℕ) (z : ℤ) :=
  8*valueAt n k (z+1) + valueAt n k (z+2) - 9*valueAt n k z

def onward (n z k : ℕ) := -dotR (swing n k z) (farPush n (k+1) z)

theorem payLink (n z k : ℕ) :
    springPay n k z = aligned n k z - onward n z k := by
  have e : -depthLap (transC n (k+1)) z = contrast n (k+1) z + farPush n (k+1) z := by
    unfold depthLap transC contrast farPush
    ring
  rw [springPay,e,aligned,onward]
  simp [dotR,Complex.mul_re]
  ring

def exportTo (n z N : ℕ) := ∑ k ∈ Finset.range N, onward n z k

theorem incomingSplit (n z N : ℕ) :
    (∑ k ∈ Finset.range N, aligned n k z) =
      (∑ k ∈ Finset.range N, springPay n k z) + exportTo n z N := by
  simp_rw [payLink,Finset.sum_sub_distrib,exportTo,sub_add_cancel]

theorem noFarContact (n m k : ℕ) (hn : 0 < n) (h : k < m) :
    onward n (2*m) k = 0 := by
  have e (j : ℤ) (a : (↑(2*m:ℕ):ℤ) ≤ j) : valueAt n (k+1) j = 0 :=
    lineQuiet n k hn j (by omega)
  rw [onward,farPush,e ((2*m:ℕ):ℤ) le_rfl,
    e (((2*m:ℕ):ℤ)+1) (by omega),e (((2*m:ℕ):ℤ)+2) (by omega)]
  simp [dotR]

end LightDeflection.Receiver
