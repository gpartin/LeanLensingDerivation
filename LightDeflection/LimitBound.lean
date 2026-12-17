import LightDeflection.NetBound
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable {q r : History} {j : CubicSite} {s : ℝ} {u : ℂ}

/-- Combining the changing-field and boundary terms permits a signed
chronological response. Only its quadratic error needs an absolute budget. -/
def errors (q r : History) (j : CubicSite) (n : ℕ) :=
  errorAt q r (screen j) sideways (n+2)

def discrepancy (q r : History) (j : CubicSite) (n : ℕ) :=
  (∑ i ∈ screen j, reading q (n+2) 0 i sideways) -
  (∑ i ∈ screen j, reading r (n+2) 0 i sideways) -
  responseAt q r (screen j) sideways (n+2)

theorem discrepancyBound (q r : History) (j : CubicSite) (n : ℕ) :
    ‖discrepancy q r j n‖ ≤ errors q r j n :=
  stepError q r (screen j) sideways (n+2)

theorem totalDecomposition (q : History) (hr : balanced r j) (N : ℕ) :
    window q (screen j) (N+2) 0 sideways = earlyTurn q j + responseTotal q r j N +
      ∑ n ∈ Finset.range N, discrepancy q r j n := by
  have z := windowLate r j N
  rw [hr,earlyTurn,hr,zero_add] at z
  rw [windowLate]
  unfold discrepancy responseTotal lateSum
  simp only [Finset.sum_sub_distrib]
  unfold lateSum at z
  rw [← z]
  ring

def finalSide (q r : History) (j : CubicSite) (P : ℝ) :=
  earlyTurn q j + P + ∑' n, discrepancy q r j n

theorem finalInterval (hr : balanced r j) {P : ℝ}
    (h : Tendsto (responseTotal q r j) atTop (𝓝 P)) (k : Summable (errors q r j)) :
    passed q (screen j) sideways (finalSide q r j P) ∧
    |finalSide q r j P - (earlyTurn q j + P)| ≤ ∑' n, errors q r j n := by
  have t := k.of_norm_bounded (discrepancyBound q r j)
  constructor
  · rw [passed,← tendsto_add_atTop_iff_nat 2]
    exact ((h.const_add (earlyTurn q j)).add t.hasSum.tendsto_sum_nat).congr
      fun n => (totalDecomposition q hr n).symm
  · rw [finalSide,add_sub_cancel_left,← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm t.norm).trans
      (t.norm.tsum_le_tsum (discrepancyBound _ _ _) k)

theorem reducedInterval (t : Starting q j s u) (hb : Bath (Stage2.history s))
    (gone : Clears q (screen j)) (hr : balanced r j) {P : ℝ}
    (h : Tendsto (responseTotal q r j) atTop (𝓝 P)) (k : Summable (errors q r j)) :
    ∃ L, Tendsto (reduced q j) atTop (𝓝 L) ∧
      |L - (threshold q j - earlyTurn q j - P)| ≤ ∑' n, errors q r j n := by
  obtain ⟨p,b⟩ := finalInterval hr h k
  refine ⟨_,(reducedPassage t hb gone _).mp p,?_⟩
  rw [← abs_neg]
  convert b using 2
  ring

end LightDeflection.Dynamic
