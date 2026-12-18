import LightDeflection.ApertureMargin
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Aperture
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable {r : Run} {t b : ℤ}

theorem armStep {B : ℕ → ℝ} (h : Controls (direction r plus t (offset b)) B)
    (n : ℕ) : ‖increments (forwardRate r t (offset b)) n‖ ≤ B n := by
  have lim : Tendsto (fun s => (sample (direction r plus t (offset b)) s n -
      sample (direction r plus t (offset b)) 0 n)/s) (𝓝[>] 0)
      (𝓝 (increments (forwardRate r t (offset b)) n)) :=
    rightSub (forwardRight r t (offset b) (n+1)) (forwardRight r t (offset b) n)
  exact le_of_tendsto lim.norm (h.2.mono fun _ hs => hs n)

theorem armFloor {B : ℕ → ℝ} (h : Controls (direction r plus t (offset b)) B)
    (N j : ℕ) :
    |increments (forwardRate r t (offset b)) (j+N)| ≤ ∑' k, B (k+N) := by
  rw [← Real.norm_eq_abs]
  exact (armStep h (j+N)).trans (((summable_nat_add_iff N).mpr h.1).le_tsum j
    (fun k _ => (norm_nonneg _).trans (armStep h (k+N))))

theorem negativeWindow {N : ℕ} (h : direction r plus t mass 0 N < 0) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), direction r plus t mass s N < 0 :=
  (rightContinuous (forwardRight r t mass N)).eventually_lt_const h

/-- An eventual recovery of the cumulative flux would still leave a failed
positive-contrast cutoff inside the observed interval. -/
theorem interrupted (loss : direction r plus 2 mass 0 35 < -3.164) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ¬ ∀ n : ℕ, 26 ≤ n →
      0 < direction r plus 2 mass s n ∧ 0 < direction r plus 4 mass s n := by
  filter_upwards [negativeWindow (loss.trans (by norm_num : (-3.164:ℝ) < 0))] with s neg
  exact fun h => (not_lt_of_ge neg.le) (h 35 (by decide)).1

attribute [local irreducible] forwardRate direction
/-- Even an arbitrarily late recovery cannot reduce an absolute majorant. -/
theorem nearViolation {B : ℕ → ℝ} (h : Controls (direction r plus 2 (offset b)) B)
    (early : -0.002674 < forwardRate r 2 (offset b) 34)
    (late : forwardRate r 2 (offset b) 35 < -0.10898) :
    160 * (0.00066 : ℝ) < ∑' k, B (k+26) := by
  have step : |forwardRate r 2 (offset b) 35 - forwardRate r 2 (offset b) 34| ≤
      ∑' k, B (k+26) := armFloor h 26 8
  linarith only [(abs_le.mp step).1, early, late]

theorem noNearBudget (x : PassageRight r 2 b)
    (early : -0.002674 < forwardRate r 2 (offset b) 34)
    (late : forwardRate r 2 (offset b) 35 < -0.10898) :
    ¬ (∑' k, x.armBound (k+26)) ≤ 0.00066 := by
  linarith only [nearViolation x.arm early late]

theorem nearRecovery (x : PassageRight r 2 b) (data : At26 r b)
    (loss : direction r plus 2 mass 0 35 < -3.164)
    (keep : direction r plus 2 mass 0 26 - 0.03 ≤ x.power) :
    ∀ᶠ n in atTop, 3.256 < direction r plus 2 mass 0 n - direction r plus 2 mass 0 35 := by
  have a : 0.092 < x.power := by linarith only [keep,data.inlet]
  filter_upwards [x.base.eventually_const_lt a] with n hn
  linarith only [hn,loss]

end LightDeflection.Dynamic.Flyby.Aperture
