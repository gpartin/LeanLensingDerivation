import LightDeflection.FullCoefficient
import LightDeflection.Sustained

/-! Necessary cost of a specified far-offset coefficient. No global
upper bound on either series or uniform weak limit is assumed. -/
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (a : Launch) (e : ℝ) {j : CubicSite}

/-- Coefficient of the actual squared force and displacement changes. -/
def squareResponse (a : Launch) (e : ℝ) (j : CubicSite) (N : ℕ) :=
  Classical.choose (finiteQuadratic a e j N)

theorem squareLimit (j : CubicSite) (N : ℕ) :
    Tendsto (fun s => penalty a e j s N / s^2) (𝓝[>] 0) (𝓝 (squareResponse a e j N)) :=
  Classical.choose_spec (finiteQuadratic a e j N)

theorem finiteFloor (hj : 2 ≤ lateral j) (N : ℕ) :
    oneFactorRate a e j N ^ 2 ≤
      4 * squareResponse a e j N * referenceTotal (along a e j 0) j N := by
  have law := ((squareLimit a e j N).const_mul 4).mul_const (referenceTotal (along a e j 0) j N)
  apply le_of_tendsto_of_tendsto ((oneFactorLimit a e hj N).pow 2) law
  filter_upwards with s
  have c : |correction a e j s N| ≤
      2 * Real.sqrt (penalty a e j s N * referenceTotal (along a e j 0) j N) :=
    finiteCross _ _ _ _
  have z : 0 ≤ penalty a e j s N * referenceTotal (along a e j 0) j N :=
    mul_nonneg (errorPositive _ _ _ _) (basePositive _ _ _)
  have v := pow_le_pow_left₀ (abs_nonneg _) c 2
  rw [sq_abs,mul_pow,Real.sq_sqrt z] at v
  change (correction a e j s N / s)^2 ≤ 4 * (penalty a e j s N / s^2) * _
  rw [div_pow]
  refine (div_le_div_of_nonneg_right v (sq_nonneg s)).trans_eq ?_
  ring

/-- If an angle coefficient c is obtained, every strictly smaller scaled
cost threshold is eventually exceeded. Each offset has its own cutoff. -/
theorem costRequired (J : ℕ → CubicSite) (off : ∀ n, 2 ≤ lateral (J n))
    (grow : Tendsto (fun n => impact (J n)) atTop atTop)
    {B C : ℕ → ℕ → ℝ}
    (h : ∀ n, Tail (sideRecord a e (J n)) (B n))
    (k : ∀ n, Tail (forwardRecord a e (J n)) (C n))
    (pos : ∀ n, 0 < brightness a e (J n))
    {S : ℝ} (p : 0 < S)
    (bright : Tendsto (fun n => brightness a e (J n)) atTop (𝓝 S))
    {c : ℝ} (observed : Tendsto (fun n => impact (J n) * deriv (totalAngle a e (J n)) 0 / mu)
      atTop (𝓝 c)) {d : ℝ} (small : d < (c*mu*S)^2/4) :
    ∀ᶠ n in atTop, ∀ᶠ N in atTop,
      d < impact (J n)^2 * squareResponse a e (J n) N * referenceTotal (along a e (J n) 0) (J n) N := by
  have t := (coefficientIff a e J grow h k pos p bright c).mp observed
  filter_upwards [((t.pow 2).div_const 4).eventually_const_lt small] with n hn
  have u := (((lateLimit a e (h n)).const_mul (impact (J n))).pow 2).div_const 4
  filter_upwards [u.eventually_const_lt hn] with N hN
  refine lt_of_lt_of_le hN ?_
  rw [mul_pow,div_le_iff₀ (by norm_num : (0:ℝ) < 4)]
  exact (mul_le_mul_of_nonneg_left (finiteFloor a e (off n) N)
    (sq_nonneg (impact (J n)))).trans_eq (by ring)

end LightDeflection.Dynamic
