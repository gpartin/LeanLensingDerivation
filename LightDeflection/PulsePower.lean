import LightDeflection.CollectiveTail
noncomputable section
namespace LightDeflection.Dynamic.Links.Collective
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Use the same row coordinates for both totals. The asymmetric
and symmetric parts are squared only after gathering at each site. -/
def power (q : History) (j : CubicSite) (β μ : ℕ → ℝ) (op : Rows → Rows → Rows) (n : ℕ) :=
  squared (expand (screen j))
    (op (pullRows q j n (β n)) (pullRows (Screen.swap j q) j n (β n))) +
  squared (expand (screen j))
    (op (moves q n (useFull n) (β n) (μ n))
      (moves (Screen.swap j q) n (useFull n) (β n) (μ n)))

private theorem oneCost (E : Patch) (L R : Rows) (t : ℝ) :
    2*t*(size E L * size E R) ≤ squared E L + t^2*squared E R := by
  have a : (size E L)^2 = squared E L := Real.sq_sqrt (positive _ _)
  have b : (size E R)^2 = squared E R := Real.sq_sqrt (positive _ _)
  rw [← a,← b]
  nlinarith only [sq_nonneg (size E L - t*size E R)]

private theorem rowCost (E : Patch) (L V R W : Rows) (t : ℝ) :
    t * (8 * envelope E L V R W) ≤
      squared E (L-R) + squared E (V-W) + t^2*(squared E (L+R) + squared E (V+W)) := by
  unfold envelope
  linarith only [oneCost E (L-R) (V+W) t,oneCost E (V-W) (L+R) t]

variable (q : History) (j : CubicSite) (β μ : ℕ → ℝ)

def mismatch := running (power q j β μ (· - ·))
def activity := running (power q j β μ (· + ·))

theorem wholeEstimate (h : Stage1.FreelyEvolves Wave.tick q) (n : ℕ) :
    4*running (allowance q j β μ) n ≤ Real.sqrt (mismatch q j β μ n * activity q j β μ n) := by
  have nn : 0 ≤ activity q j β μ n := by
    unfold activity running power
    exact Finset.sum_nonneg fun _ _ => add_nonneg (positive _ _) (positive _ _)
  have p : 0 ≤ running (allowance q j β μ) n :=
    Finset.sum_nonneg fun i _ => (abs_nonneg _).trans (allowed j β μ h i)
  have k : ∀ t : ℝ, 0 ≤ t →
      t * |8 * running (allowance q j β μ) n| ≤
      mismatch q j β μ n + t^2*activity q j β μ n := by
    intro t _
    rw [abs_of_nonneg (by positivity : 0 ≤ 8 * running (allowance q j β μ) n)]
    unfold mismatch activity running
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    exact rowCost _ _ _ _ _ t
  have est := optimizeScale nn k
  rw [abs_of_nonneg (by positivity : 0 ≤ 8 * running (allowance q j β μ) n)] at est
  linarith only [est]

private theorem squareCheck {x c d : ℝ} (p : 0 < x) (k : 4*c ≤ Real.sqrt d)
    (b : 25*d ≤ 1764*x^2) : c ≤ 21*x/10 := by
  have cmp : Real.sqrt d ≤ 42*x/5 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity,by linarith only [b]⟩
  linarith only [cmp,k]

attribute [local irreducible] earlyTurn window screen mismatch activity allowance

theorem fieldTest (h : Stage1.FreelyEvolves Wave.tick q)
    (sh : Shares (-earlyTurn q j) (-halfScreen q (screen j) sideways 2))
    (bound : ∀ n, 25*(mismatch q j β μ n * activity q j β μ n) ≤
      1764*(-earlyTurn q j)^2) : persistentSide q j := by
  refine allCutoffs j β μ h sh (21*(-earlyTurn q j)/10) ?_ ?_
  · exact fun n => squareCheck (sharesBounds sh).1 (wholeEstimate q j β μ h n) (bound n)
  · exact le_of_eq (by ring)

end LightDeflection.Dynamic.Links.Collective
