import LightDeflection.PayLaw
import LightDeflection.PayPrelude
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def springTo (n z N : ℕ) := ∑ k ∈ Finset.range N, springPay n k z
def takenTo (n z N : ℕ) := -(∑ k ∈ Finset.range N, siteWork n k z)

theorem stillMotion (n z k : ℕ) (hn : 0 < n) (h : 2*k < z) : motionAt n z k = 0 := by
  obtain ⟨a,b,c,d⟩ := stillPair n k hn z (by omega)
  simp [motionAt,Dynamic.kinetic,a,b,c,d]

theorem payPrefix (n z N : ℕ) (hn : 0 < n) (hz : 0 < z) :
    springTo n z N - takenTo n z N = motionAt n z N := by
  have t := Finset.sum_congr (show Finset.range N = Finset.range N from rfl)
    (fun k _ => paidStep n k z)
  rw [Finset.sum_range_sub,stillMotion n z 0 hn (by omega),sub_zero,
    Finset.sum_add_distrib] at t
  rw [springTo,takenTo,sub_neg_eq_add,t]

theorem stationBalance (n z N : ℕ) (hn : 0 < n) (hz : 0 < z) :
    takenTo n z N ≤ springTo n z N ∧
    (takenTo n z N = springTo n z N ↔
      transC n (N+1) z = transC n N z ∧ transP n (N+1) z = transP n N z) := by
  have a := payPrefix n z N hn hz
  refine ⟨sub_nonneg.mp (a.symm ▸ motionPos n z N),?_⟩
  rw [eq_comm,← sub_eq_zero,a,motionAt,Dynamic.kinetic,Dynamic.kinetic,← add_div,
    div_eq_zero_iff]
  have e (x y : ℂ) : Complex.normSq x + Complex.normSq y = 0 ↔ x = 0 ∧ y = 0 := by
    rw [add_eq_zero_iff_of_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)]
    simp
  rw [e,sub_eq_zero,sub_eq_zero,or_iff_left (by norm_num)]

theorem firstMotion (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    motionAt n (2*m) m = 361/2 * linePower n m m := by
  obtain ⟨a,b⟩ := frontRest n m hn hm
  rw [motionAt,show ((2*m:ℕ):ℤ) = 2*(m:ℤ) by omega,Dynamic.kinetic,Dynamic.kinetic,a,b,
    sub_zero,sub_zero]
  simp only [transC,transP,valueAt,linePower,signalPower]
  ring

theorem firstPositive (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    361/2 * Complex.normSq (valueAt n (m+1) (2*m)) ≤ motionAt n (2*m) m ∧
    0 < motionAt n (2*m) m := by
  rw [firstMotion n m hn hm]
  have e : Complex.normSq (valueAt n (m+1) (2*m)) ≤ linePower n m m :=
    le_add_of_nonneg_right (Complex.normSq_nonneg _)
  exact ⟨mul_le_mul_of_nonneg_left e (by norm_num),mul_pos (by norm_num)
    ((planeFirst n m hn).trans_le e)⟩

end LightDeflection.Receiver
