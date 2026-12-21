import LightDeflection.ApertureTail
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Aperture
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
variable {r : Run} {t b : ℤ}

/-- A finite signed change lower bounds the entire remaining absolute control. -/
theorem blockFloor {B : ℕ → ℝ} (h : Controls (direction r plus t (offset b)) B)
    (N L : ℕ) :
    |forwardRate r t (offset b) (L+N) - forwardRate r t (offset b) N| ≤ ∑' k, B (k+N) := by
  let d := forwardRate r t (offset b)
  have step (n : ℕ) : |increments d n| ≤ B n := by
    rw [← Real.norm_eq_abs]
    exact armStep h n
  have cut : ∑ k ∈ Finset.range L, increments d (k+N) = d (L+N) - d N := by
    simpa only [zero_add, Nat.add_right_comm _ 1 N, increments] using
      (Finset.sum_range_sub (fun k => d (k+N)) L)
  change |d (L+N) - d N| ≤ _
  rw [← cut]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact (Finset.sum_le_sum (fun k _ => step (k+N))).trans
    (((summable_nat_add_iff N).mpr h.1).sum_le_tsum _ (fun k _ =>
      (abs_nonneg _).trans (step (k+N))))

attribute [local irreducible] direction forwardRate

theorem nearBlock {B : ℕ → ℝ} (h : Controls (direction r plus 2 (offset b)) B)
    (a : -0.002674 < forwardRate r 2 (offset b) 26)
    (c : forwardRate r 2 (offset b) 50 < -13.08573) :
    13.083 < ∑' k, B (k+26) := by
  have step : |forwardRate r 2 (offset b) 50 - forwardRate r 2 (offset b) 26| ≤
      ∑' k, B (k+26) := blockFloor h 26 24
  linarith only [(abs_le.mp step).1,a,c]

theorem farViolation {B : ℕ → ℝ} (h : Controls (direction r plus 4 (offset b)) B)
    (a : -0.005024 < forwardRate r 4 (offset b) 49)
    (c : forwardRate r 4 (offset b) 50 < -0.024316) :
    15 * (0.00125 : ℝ) < ∑' k, B (k+26) := by
  have step : |forwardRate r 4 (offset b) 50 - forwardRate r 4 (offset b) 49| ≤
      ∑' k, B (k+26) := armFloor h 26 23
  linarith only [(abs_le.mp step).1,a,c]

theorem recoveryAt50 (x : PassageRight r 2 b) (y : PassageRight r 4 b)
    (data : At26 r b) (keep : direction r plus 2 mass 0 26 - 0.03 ≤ x.power)
    (u : direction r plus 2 mass 0 50 < -291.029)
    (v : direction r plus 4 mass 0 50 < -1.406) :
    ∀ᶠ n in atTop,
      291.121 < direction r plus 2 mass 0 n - direction r plus 2 mass 0 50 ∧
      1.406 < direction r plus 4 mass 0 n - direction r plus 4 mass 0 50 := by
  have a : 0.092 < x.power := by linarith only [keep,data.inlet]
  filter_upwards [x.base.eventually_const_lt a,y.base.eventually_const_lt y.positive] with n hn hm
  exact ⟨by linarith only [hn,u],by linarith only [hm,v]⟩

end LightDeflection.Dynamic.Flyby.Aperture
