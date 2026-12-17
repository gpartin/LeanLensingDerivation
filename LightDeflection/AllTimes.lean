import LightDeflection.Optimize
import LightDeflection.CrossSum
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable {q r : History} {j : CubicSite} {E R : ℝ}

def referenceTotal (r : History) (j : CubicSite) (N : ℕ) :=
  ∑ n ∈ Finset.range N, referenceSeries r j n

theorem penaltyNonneg (q r : History) (j : CubicSite) (n : ℕ) :
    0 ≤ errors q r j n := (norm_nonneg _).trans (discrepancyBound _ _ _ _)

theorem finiteCross (q r : History) (j : CubicSite) (N : ℕ) :
    |responseTotal q r j N| ≤ 2 * Real.sqrt (errorTotal q r j N * referenceTotal r j N) := by
  apply optimizeScale (Finset.sum_nonneg fun n _ => referenceNonneg r j n)
  intro t ht
  change t * |∑ n ∈ Finset.range N, responseSeries q r j n| ≤
    (∑ n ∈ Finset.range N, errors q r j n) + t^2 * ∑ n ∈ Finset.range N, referenceSeries r j n
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) ht).trans ?_
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun n _ => scaledResponse q r (screen j) sideways (n+2) t ht

theorem finiteDrift (q : History) (hr : balanced r j) (N : ℕ) :
    |window q (screen j) (N+2) 0 sideways - earlyTurn q j| ≤
      loss (errorTotal q r j N) (referenceTotal r j N) := by
  exact combineCosts (by rw [← sub_sub]; exact totalError q hr N) (finiteCross q r j N)

theorem lossMono {e b : ℝ} (a : 0 ≤ e) (p : 0 ≤ b) (h : e ≤ E) (k : b ≤ R) :
    loss e b ≤ loss E R :=
  add_le_add h (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul h k p (a.trans h))) (by norm_num))

/-- Uniform bounds on finite sums yield an actual limit and an interval at
every cutoff. No local clearance or sign assumption is used. -/
theorem everyCutoff (hr : balanced r j)
    (he : ∀ N, errorTotal q r j N ≤ E) (hb : ∀ N, referenceTotal r j N ≤ R) :
    (∃ T, passed q (screen j) sideways T ∧ |T - earlyTurn q j| ≤ loss E R) ∧
    ∀ N, |window q (screen j) (N+2) 0 sideways - earlyTurn q j| ≤ loss E R := by
  have bound (N : ℕ) := (finiteDrift q hr N).trans
    (lossMono (show 0 ≤ errorTotal q r j N from
      Finset.sum_nonneg (s:=Finset.range N) fun n _ => penaltyNonneg q r j n)
      (show 0 ≤ referenceTotal r j N from Finset.sum_nonneg fun n _ => referenceNonneg r j n)
      (he N) (hb N))
  have k := summable_of_sum_range_le (penaltyNonneg q r j) he
  have b := summable_of_sum_range_le (referenceNonneg r j) hb
  have p := (finalInterval hr (q:=q) (responseSummable k b).hasSum.tendsto_sum_nat k).1
  have t := (tendsto_add_atTop_iff_nat 2).mpr p
  exact ⟨⟨_,p,le_of_tendsto ((t.sub_const (earlyTurn q j)).abs)
    (Eventually.of_forall bound)⟩,bound⟩

end LightDeflection.Dynamic
