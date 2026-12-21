import LightDeflection.PayStation
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def exteriorMotion (n z N : ℕ) :=
  ∑ j ∈ Finset.range (extent N z), motionAt n (z+j) N
def exteriorPay (n z N : ℕ) := integralOn springPay n z N
def exteriorTaken (n z N : ℕ) := absorbedPart n z N - suppliedPart n z N

theorem regionBalance (n z N : ℕ) (hn : 0 < n) (hz : 0 < z) :
    exteriorPay n z N - exteriorTaken n z N = exteriorMotion n z N := by
  unfold exteriorTaken
  rw [sub_sub_eq_add_sub,add_sub_assoc,(parts n z N).2,← sumIsWork,
    exteriorPay,rowForm,rowForm,Finset.sum_comm,Finset.sum_comm (s:=Finset.range N)
      (t:=Finset.range (extent N z)) (f:=fun k j => siteWork n k (z+j)),← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [springTo,takenTo,sub_neg_eq_add] using payPrefix n (z+j) N hn (by omega)

theorem frontRetained (n m N : ℕ) (h : m ≤ N) :
    motionAt n (2*N) N ≤ exteriorMotion n (2*m) N := by
  let f := fun j => motionAt n (2*m+j) N
  have a := Finset.single_le_sum (f:=f) (fun j _ => motionPos n (2*m+j) N)
    (Finset.mem_range.mpr (by unfold extent; omega : 2*N-2*m < extent N (2*m)))
  unfold f at a
  rw [show 2*m+(2*N-2*m)=2*N by omega] at a
  exact a

theorem regionStrict (n m N : ℕ) (hn : 0 < n) (hm : 0 < m) (h : m ≤ N) :
    exteriorTaken n (2*m) N < exteriorPay n (2*m) N ∧
    361/2 * Complex.normSq (valueAt n (N+1) (2*N)) ≤
      exteriorPay n (2*m) N - exteriorTaken n (2*m) N := by
  rw [← sub_pos,regionBalance n (2*m) N hn (by omega)]
  have a := frontRetained n m N h
  have b := firstPositive n N hn (by omega)
  exact ⟨b.2.trans_le a,b.1.trans a⟩

theorem grossTest (n z N : ℕ) (hn : 0 < n) (hz : 0 < z) :
    absorbedPart n z N < exteriorPay n z N ↔ suppliedPart n z N < exteriorMotion n z N := by
  rw [← regionBalance n z N hn hz,exteriorTaken]
  constructor <;> intro a <;> linarith only [a]

end LightDeflection.Receiver
