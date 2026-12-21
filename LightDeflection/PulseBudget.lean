import LightDeflection.CollectivePassage
noncomputable section
namespace LightDeflection.Dynamic.Links.Collective
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Subtract the known direct term once. All subsequent ticks are whole. -/
def useFull (n : ℕ) : ℝ := if n = 0 then 0 else 1

def allowance (q : History) (j : CubicSite) (β μ : ℕ → ℝ) (n : ℕ) :=
  cap q j n (useFull n) (β n) (μ n)

def residualAt (q : History) (j : CubicSite) (n : ℕ) :=
  Screen.late q j n - if n = 0 then 2*directAt q j 0 else 0

variable {q : History} (j : CubicSite) (β μ : ℕ → ℝ)

attribute [local irreducible] window earlyTurn screen directAt Screen.late cap

theorem allowed (h : Stage1.FreelyEvolves Wave.tick q) (n : ℕ) :
    |residualAt q j n| ≤ allowance q j β μ n := by
  have b := centeredBound q j n (useFull n) (β n) (μ n) h
  have eq : center q j n (useFull n) = if n = 0 then 2*directAt q j 0 else 0 := by
    by_cases z : n = 0
    · subst n; simp [center,useFull]
    · simp [center,useFull,z]
  rw [eq] at b
  exact b

theorem recordEq (q : History) (j : CubicSite) (n : ℕ) :
    window q (screen j) (n+3) 0 sideways =
      earlyTurn q j + 2*directAt q j 0 + running (residualAt q j) (n+1) := by
  rw [show n+3=n+1+2 by rfl,Screen.through]
  simp [running,residualAt,Finset.sum_sub_distrib]

theorem recordBound (h : Stage1.FreelyEvolves Wave.tick q) (n : ℕ) :
    |running (residualAt q j) n| ≤ running (allowance q j β μ) n :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => allowed j β μ h k)

private theorem marginTest {x y a v : ℝ} (s : Shares (-x) (-y))
    (b : 10*a ≤ 21*(-x)) (k : v ≤ a) : x + 2*y + v < 0 := by
  linarith only [s.1,b,k]

theorem allCutoffs (h : Stage1.FreelyEvolves Wave.tick q)
    (sh : Shares (-earlyTurn q j) (-halfScreen q (screen j) sideways 2))
    (L : ℝ) (bound : ∀ n, running (allowance q j β μ) n ≤ L)
    (gap : 10*L ≤ 21*(-earlyTurn q j)) : persistentSide q j := by
  have nn (n) := (abs_nonneg _).trans (allowed j β μ h n)
  have sm : Summable (allowance q j β μ) := by
    refine summable_of_sum_le nn (show ∀ u : Finset ℕ, (∑ i ∈ u, allowance q j β μ i) ≤ L from ?_)
    intro u
    obtain ⟨N,k⟩ := u.exists_nat_subset_range
    exact (Finset.sum_le_sum_of_subset_of_nonneg k (fun i _ _ => nn i)).trans (bound N)
  have fin : Summable (residualAt q j) :=
    sm.of_norm_bounded fun n => by rw [Real.norm_eq_abs]; exact allowed j β μ h n
  have lim : Tendsto (running (residualAt q j)) atTop (𝓝 (∑' n, residualAt q j n)) :=
    fin.hasSum.tendsto_sum_nat
  have up (n) := (le_abs_self _).trans ((recordBound j β μ h n).trans (bound n))
  have test {v : ℝ} (k : v ≤ L) : earlyTurn q j + 2*directAt q j 0 + v < 0 := by
    rw [directAt,zero_add]
    exact marginTest sh gap k
  constructor
  · refine ⟨earlyTurn q j + 2*directAt q j 0 + ∑' n, residualAt q j n,?_,
      test (le_of_tendsto lim (Eventually.of_forall up))⟩
    unfold passed
    apply (tendsto_add_atTop_iff_nat 3).mp
    have t := (tendsto_add_atTop_iff_nat 1).mpr lim
    exact (t.const_add (earlyTurn q j + 2*directAt q j 0)).congr'
      (Eventually.of_forall fun n => (recordEq q j n).symm)
  · rintro (_|n)
    · rw [zero_add,← earlyTurn]
      exact (reserveBounds sh).1
    · rw [show n.succ+2 = n+3 by rfl,recordEq]
      exact test (up _)

end LightDeflection.Dynamic.Links.Collective
