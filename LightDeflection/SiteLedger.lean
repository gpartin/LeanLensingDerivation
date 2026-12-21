import LightDeflection.StripBound
import LightDeflection.LinkSquares
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

def receipt (q : History) (k : ℕ) (i : CubicSite) (d : C19Neighbor) :=
  max 0 (Carrier.flow q k i d)
def sent (q : History) (k : ℕ) (i : CubicSite) (d : C19Neighbor) :=
  max 0 (-Carrier.flow q k i d)

theorem matched (q : History) (k : ℕ) (i : CubicSite) (d : C19Neighbor) :
    receipt q k (nb i d) (c19Reverse d) = sent q k i d := by
  rw [receipt,Carrier.reverse,sent]

theorem paid (q : History) (k : ℕ) (i : CubicSite) (d : C19Neighbor) :
    receipt q k i d + sent q k i d = |Carrier.flow q k i d| ∧
    receipt q k i d - sent q k i d = Carrier.flow q k i d := by
  unfold receipt sent
  rcases le_total 0 (Carrier.flow q k i d) with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h),abs_of_nonneg h]
    simp
  · rw [max_eq_left h,max_eq_right (neg_nonneg.mpr h),abs_of_nonpos h]
    simp

def moved (q : History) (k : ℕ) (i : CubicSite) :=
  ∑ d, (receipt q k i d + sent q k i d)

theorem gross (q : History) (k : ℕ) (i : CubicSite) :
    moved q k i ≤ Carrier.energy q k i + Carrier.energy q (k+1) i := by
  unfold Carrier.energy
  rw [add_add_add_comm]
  refine le_add_of_nonneg_of_le (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg _)) (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))) ?_
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro d _
  have w : 0 ≤ c19Weight d := by unfold c19Weight; split <;> norm_num
  rw [(paid q k i d).1,Carrier.flow,abs_mul,abs_of_nonneg w,← mul_add]
  exact mul_le_mul_of_nonneg_left (fluxBound ..) w

theorem siteLedger {q : History} (hq : Stage1.FreelyEvolves Wave.tick q) (N : ℕ) (i : CubicSite) :
    Carrier.energy q N i + (∑ k ∈ Finset.range N, ∑ d, sent q k i d) =
    Carrier.energy q 0 i + (∑ k ∈ Finset.range N, ∑ d, receipt q k i d) +
      ∑ k ∈ Finset.range N, Carrier.exchange q k i := by
  have b (k : ℕ) :
      Carrier.energy q (k+1) i - Carrier.energy q k i = Carrier.exchange q k i +
        ((∑ d, receipt q k i d) - ∑ d, sent q k i d) := by
    rw [Carrier.balance hq,← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun d _ => (paid q k i d).2.symm
  have t := Finset.sum_congr (show Finset.range N = Finset.range N from rfl) (fun k _ => b k)
  rw [Finset.sum_range_sub (fun k => Carrier.energy q k i),Finset.sum_add_distrib,Finset.sum_sub_distrib] at t
  linarith only [t]

end LightDeflection.Receiver
