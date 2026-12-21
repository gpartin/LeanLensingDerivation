import LightDeflection.ImpulsePassage
import LightDeflection.FieldBound
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Local square envelope, with both centered differences and all four
end-layer norm terms of the transverse current retained. -/
def currentCost (u v w a b c : ℂ) :=
  (pairCost b (w-u) + pairCost v (c-a))/2 +
  (Complex.normSq c + Complex.normSq a + Complex.normSq w + Complex.normSq u)/4

theorem currentSize (u v w a b c : ℂ) :
    |Carrier.flux u v w a b c| ≤ currentCost u v w a b c := by
  have p := abs_le.mp (pairCostBound b (w-u))
  have q := abs_le.mp (pairCostBound v (c-a))
  rw [Carrier.flux,currentCost,abs_le]
  constructor <;> linarith [Complex.normSq_nonneg u,Complex.normSq_nonneg w,
    Complex.normSq_nonneg a,Complex.normSq_nonneg c]

def sizeAt (f : Field) (n : ℕ) (i l : CubicSite) :=
  currentCost (f n i) (f (n+1) i) (f (n+2) i)
    (f n l) (f (n+1) l) (f (n+2) l)

variable (L : Window) (j : CubicSite) (s : ℝ) (t : ℤ)
def layerBudget (w : Bond) (n : ℕ) :=
  layer j n t (fun i d => |w i d|) (sizeAt (L.read (launchField j s)) n)

theorem budgetBound (w : Bond) (n : ℕ) :
    |collected L j (n+1) t w s - collected L j n t w s| ≤ layerBudget L j s t w n := by
  rw [layerChange,layerBudget,layer,layer,plane,plane]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro d _
  split
  · have pos : 0 ≤ c19Weight d := by unfold c19Weight; split <;> norm_num
    rw [abs_mul,abs_mul,abs_of_nonneg pos]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (currentSize _ _ _ _ _ _) pos) (abs_nonneg _)
  · simp

theorem powerBound (n : ℕ) : |powerStep L j s t n| ≤ layerBudget L j s t mass n := by
  rw [← powerChange]
  exact budgetBound L j s t mass n

theorem sideBound (n : ℕ) :
    |sideStep L j s t n| ≤ layerBudget L j s t (offset (lateral j)) n := by
  rw [← sideChange,fromForces,fromForces]
  exact budgetBound L j s t _ n

/-- Remaining cost controls every partial tail and the completed total. -/
theorem tailControl {x b : ℕ → ℝ} (bound : ∀ n, |x n| ≤ b n) (sm : Summable b)
    (N : ℕ) :
    (∀ m, |(∑ n ∈ Finset.range (N+m), x n) - ∑ n ∈ Finset.range N, x n| ≤
      ∑' n, b (N+n)) ∧
    |(∑' n, x n) - ∑ n ∈ Finset.range N, x n| ≤ ∑' n, b (N+n) := by
  have a := sm.of_norm_bounded (f:=x) (fun n => by simpa only [Real.norm_eq_abs] using bound n)
  have r : Summable (fun n => b (N+n)) := by
    simpa only [Nat.add_comm N] using (summable_nat_add_iff N).mpr sm
  have h (m : ℕ) : |(∑ n ∈ Finset.range (N+m), x n) - ∑ n ∈ Finset.range N, x n| ≤
      ∑' n, b (N+n) := by
    rw [Finset.sum_range_add,add_sub_cancel_left]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun n _ => bound (N+n)).trans
      (r.sum_le_tsum _ (fun n _ => (abs_nonneg _).trans (bound (N+n)))))
  refine ⟨h,?_⟩
  have u := (tendsto_add_atTop_iff_nat N).mpr (a.hasSum.tendsto_sum_nat)
  apply le_of_tendsto (u.sub_const (∑ n ∈ Finset.range N, x n)).abs
  exact Eventually.of_forall (fun n => by simpa only [Nat.add_comm N] using h n)
end LightDeflection.Dynamic.Flyby.Modes
