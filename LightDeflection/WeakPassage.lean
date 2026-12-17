import LightDeflection.Sustained
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

private theorem compareRates {m C R : ℝ} {f : ℝ → ℝ}
    (rate : Tendsto (fun s => -f s / s) (𝓝[>] 0) (𝓝 m))
    (small : 2 * Real.sqrt (C*R) < m) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, loss (C*s^2) R < -f s := by
  filter_upwards [weakLoss.eventually_lt rate small,self_mem_nhdsWithin] with s h hs
  exact (div_lt_div_iff_of_pos_right (show 0 < s from hs)).mp h

private theorem scaleGap {a : Launch} {e : ℝ} {j : CubicSite} {C R : ℝ}
    (hj : 2 ≤ lateral j) (small : 2 * Real.sqrt (C*R) < margin a j) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, loss (C*s^2) R < -earlyTurn (along a e j s) j :=
  compareRates (f:=fun s => earlyTurn (along a e j s) j) (firstRate a e hj) small

/-- Uniform in the observation horizon. At any reversal either the reference
budget has been exceeded or the squared response exceeds the given scale. -/
theorem reversalAlternative (a : Launch) (e : ℝ) {j : CubicSite} {C R : ℝ}
    (hj : 2 ≤ lateral j) (small : 2 * Real.sqrt (C*R) < margin a j) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ N, 0 ≤ window (along a e j s) (screen j) (N+2) 0 sideways →
      R < referenceTotal (along a e j 0) j N ∨ C*s^2 < penalty a e j s N := by
  filter_upwards [scaleGap (e:=e) hj small] with s hs
  intro N turn
  by_contra! h
  let q := along a e j s
  let r := along a e j 0
  have u := errorPositive q r j N
  have v := basePositive r j N
  have k := (finiteDrift q (referenceBalanced a e j) N).trans (lossMono u v h.2 h.1)
  exact (not_lt_of_ge turn) (strictInward k hs)

/-- Sufficient tail estimates on the actual two-plane experiment. The
finite quadratic estimate alone does not provide these uniform constants. -/
theorem weakPassage (a : Launch) (e : ℝ) {j : CubicSite} {C R : ℝ}
    (hj : 2 ≤ lateral j)
    (base : ∀ N, referenceTotal (along a e j 0) j N ≤ R)
    (cost : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ N, penalty a e j s N ≤ C*s^2)
    (small : 2 * Real.sqrt (C*R) < margin a j) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, persistentSide (along a e j s) j := by
  filter_upwards [cost,scaleGap (e:=e) hj small] with s hs gap
  exact uniformTurn (q:=along a e j s) (referenceBalanced a e j) hs base gap

end LightDeflection.Dynamic
