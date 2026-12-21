import LightDeflection.KickCount
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def activeFraction (n m : ℕ) (b : ℝ) :=
  pitchStep n * ((active (testShot 76 n) m (76*n) b).card:ℝ)

theorem kickLower (n m : ℕ) (le : m ≤ 76*n) (b : ℝ) (hb : 0 < b) :
    activeFraction n m b * b^2 ≤ 4 * driveWeight 76 n m := by
  have s : 0 ≤ pitchStep n := by unfold pitchStep PulseSpeed.mesh; positivity
  have u := kickBudget (testShot 76 n) le
  have w := countLower (testShot 76 n) m (76*n) b hb
  have t := w.trans ((le_add_of_nonneg_right
    (by positivity : 0 ≤ 2 * (testShot 76 n).tailScore m (76*n) ^ 2)).trans u)
  unfold activeFraction driveWeight
  linarith only [mul_le_mul_of_nonneg_left t s]

theorem manyKicks (m : ℕ → ℕ) (r : ∀ n, n ≤ m n ∧ m n ≤ 2*n)
    {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (h : ∀ᶠ n in atTop, c ≤ activeFraction n (m n) b) :
    sustained (fun n => afterAt 76 n (m n)) := by
  apply (forceIff 76 (by decide) m r).mpr
  refine ⟨c*b^2/4,by positivity,?_⟩
  filter_upwards [h] with n hi
  have a := kickLower n (m n) (by have := r n; omega) b hb
  linarith only [a,mul_le_mul_of_nonneg_right hi (sq_nonneg b)]

theorem kickNonzero (m : ℕ → ℕ) (r : ∀ n, n ≤ m n ∧ m n ≤ 2*n)
    (h : sustained (fun n => pitchStep n * kickMass (testShot 76 n) (m n) (76*n))) :
    sustained (fun n => afterAt 76 n (m n)) := by
  apply (forceIff 76 (by decide) m r).mpr
  obtain ⟨ε,he,g⟩ := h
  refine ⟨ε/4,by positivity,?_⟩
  filter_upwards [g] with n hn
  have s : 0 ≤ pitchStep n := by unfold pitchStep PulseSpeed.mesh; positivity
  have a := kickBudget (testShot 76 n) (m:=m n) (N:=76*n) (by have := r n; omega)
  have t := (le_add_of_nonneg_right
    (by positivity : 0 ≤ 2 * (testShot 76 n).tailScore (m n) (76*n) ^ 2)).trans a
  unfold driveWeight
  linarith only [hn,mul_le_mul_of_nonneg_left t s]

end LightDeflection.Receiver
