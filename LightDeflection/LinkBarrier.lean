import LightDeflection.EntryShares
import LightDeflection.LinkRecord

/-! Explicit one-sided thresholds for the signed paired transfers. -/
noncomputable section
namespace LightDeflection.Dynamic.Links
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

attribute [local irreducible] window earlyTurn rest total carried halfScreen

private theorem reserveArithmetic {x y : ℝ} (h : Shares (-x) (-y)) :
    x < 0 ∧ 155 * (-x) < 100 * (-(x+y)) ∧ 100 * (-(x+y)) < 195 * (-x) := by
  refine ⟨neg_pos.mp (sharesBounds h).1,?_⟩
  constructor <;> linarith only [h.1,h.2]

theorem reserveBounds {q : History} {j : CubicSite}
    (h : Shares (-earlyTurn q j) (-halfScreen q (screen j) sideways 2)) :
    earlyTurn q j < 0 ∧ 155 * (-earlyTurn q j) < 100 * (-carried q (screen j) sideways) ∧
      100 * (-carried q (screen j) sideways) < 195 * (-earlyTurn q j) := by
  unfold carried
  rw [← earlyTurn]
  exact reserveArithmetic h

private theorem largeChannel (x : Index → ℝ) (z : ℝ) (gt : 155*z < 100*total x) :
    ∃ p ∈ channels, 155*z < 4200*x p := by
  by_contra! h
  have v := Finset.sum_le_sum (s:=channels) (fun p hp => h p hp)
  rw [← Finset.mul_sum,Finset.sum_const,countPairs,nsmul_eq_mul] at v
  norm_num at v
  unfold total at gt
  linarith only [gt,v]

private theorem crossing {x y z : ℝ} (k : 155*x < 100 * (-y)) (p : 0 ≤ y+z) :
    155*x < 100*z := by linarith

/-- No tail hypothesis. Equality with zero is already a reversal for this test. -/
theorem required {q : History} {j : CubicSite}
    (hq : Shares (-earlyTurn q j) (-halfScreen q (screen j) sideways 2))
    (N : ℕ) (h : 0 ≤ window q (screen j) (N+3) 0 sideways) :
    155 * (-earlyTurn q j) < 100 * total (fun p => rest q j p N) ∧
    ∃ p ∈ channels, 155 * (-earlyTurn q j) < 4200 * rest q j p N := by
  rw [atCutoff] at h
  obtain ⟨_,lo,_⟩ := reserveBounds hq
  have k := @crossing (-earlyTurn q j) (carried q (screen j) sideways)
    (total (fun p => rest q j p N)) lo h
  exact And.intro k (largeChannel (fun p => rest q j p N) (-earlyTurn q j) k)

private theorem enough {x y z : ℝ} (k : 155*x < 100*y) (h : 100*z ≤ 155*x) :
    z < y := by linarith

/-- Individual signed records can converge even if their absolute increments
are not summable. Caps apply to every running total, not only its limit. -/
theorem lasting {q : History} {j : CubicSite} (b z : Index → ℝ)
    (shares : Shares (-earlyTurn q j) (-halfScreen q (screen j) sideways 2))
    (cap : ∀ p ∈ channels, ∀ N, rest q j p N ≤ b p)
    (limits : ∀ p ∈ channels, Tendsto (rest q j p) atTop (𝓝 (z p)))
    (bound : 100*total b ≤ 155*(-earlyTurn q j)) : persistentSide q j := by
  obtain ⟨neg,lo,_⟩ := reserveBounds shares
  have gap := @enough (-earlyTurn q j) (-carried q (screen j) sideways) (total b) lo bound
  refine signedTest q j b z ?_ cap limits gap
  rw [← earlyTurn]
  exact neg

end LightDeflection.Dynamic.Links
