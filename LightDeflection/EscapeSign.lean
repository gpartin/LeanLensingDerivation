import LightDeflection.MovingBearing
import LightDeflection.EscapeCone
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (j : CubicSite) (s : ℝ) (cut : ℕ → ℤ)

theorem noSourceTurn (n : ℕ) : beamMoment j 0 cut (inwardAxis j) n = 0 :=
  centerEnergy j _ n

theorem escapeEnergy {p : ℝ} (pos : 0 < p)
    (h : linearRate (beamMoment j s cut (ahead j)) p) :
    ∀ᶠ n in atTop, p/8 ≤ frontEnergy j s (cut n) n := by
  unfold linearRate at h
  filter_upwards [eventually_ge_atTop 1,
    h.eventually (lt_mem_nhds (show p/2 < p by linarith))] with n hn hq
  have one : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := by linarith
  have step := (lt_div_iff₀ hn').mp hq
  have cap : beamMoment j s cut (ahead j) n ≤ 2*((n:ℝ)+1)*frontEnergy j s (cut n) n :=
    capFront j s _ n
  by_contra! bad
  have e := mul_lt_mul_of_pos_left bad (show 0 < 2*((n:ℝ)+1) by positivity)
  linarith only [step,cap,e,mul_le_mul_of_nonneg_left one pos.le]

/-- A nonzero inward slope can persist even if the impulse never settles.
The forward floor uses an upper bound on the energy behind the cut. -/
theorem sustainedCone {n : ℕ} (hn : 0 < n) {f y B : ℝ} (hf : 0 < f) (hy : 0 < y)
    (hb : 0 < B) (bound : frontEnergy j s (cut n) n ≤ B)
    (forward : f * n ≤ firstMoment j s (ahead j) 0 + integratedWork j s (ahead j) n +
      transportSum j s alongAxis n - ((cut n:ℝ) - depth j) * rearEnergy j s (cut n) n)
    (lateral : y * n ≤ (∑ k ∈ Finset.range n, (2 * ((n:ℝ)-k) - 1) *
      transfer j s sideways k) + remaining j s cut (inwardAxis j) n) :
    f/4 ≤ frontEnergy j s (cut n) n ∧ y/(4*B) ≤ heading j s cut n := by
  have one : (1:ℝ) ≤ n := by exact_mod_cast hn
  have pos : (0:ℝ) < n := by positivity
  have z : f*n ≤ beamMoment j s cut (ahead j) n := by
    rw [← fullMotion j s _ _ (measureAhead j),splitCloud j s (cut n)] at forward
    unfold beamMoment
    linarith only [forward,capRear j s (cut n) n]
  have l : y*n ≤ beamMoment j s cut (inwardAxis j) n := by
    rwa [directLateral]
  have cap : beamMoment j s cut (ahead j) n ≤ 2*((n:ℝ)+1)*frontEnergy j s (cut n) n :=
    capFront j s _ n
  constructor
  · by_contra! bad
    have e := mul_lt_mul_of_pos_left bad (show 0 < 2*((n:ℝ)+1) by positivity)
    linarith only [z,cap,e,mul_le_mul_of_nonneg_left one hf.le]
  · unfold heading
    apply (div_le_div_iff₀ (by positivity) (lt_of_lt_of_le (mul_pos hf pos) z)).mpr
    have up : beamMoment j s cut (ahead j) n ≤ 4*B*n := by
      have g := cap.trans (mul_le_mul_of_nonneg_left bound (by positivity))
      linarith only [g,mul_le_mul_of_nonneg_left one hb.le]
    linarith only [mul_le_mul_of_nonneg_left up hy.le,mul_le_mul_of_nonneg_right l hb.le]

/-- Two allocations with the same total vector and the same length of
each contribution. This is a kinematic test, not a native solution. -/
theorem momentumAmbiguity :
    ∃ x y u v a b c d : ℝ, 0 < x ∧ u < 0 ∧ 0 < a ∧ c < 0 ∧ 0 < y ∧ b < 0 ∧
      0 < x+u ∧ 0 < y+v ∧ x+u = a+c ∧ y+v = b+d ∧
      x^2+y^2 = a^2+b^2 ∧ u^2+v^2 = c^2+d^2 := by
  exact ⟨3,9,-1,-8,9,-3,-7,4,by norm_num⟩

end LightDeflection.Dynamic.Flyby.Modes
