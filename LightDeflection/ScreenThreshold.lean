import LightDeflection.OutwardRate

/-! Sufficient native detector test with no independent bound on the
total reference activity. -/
noncomputable section
namespace LightDeflection.Dynamic.Screen
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

private theorem positiveBound {f b : ℕ → ℝ}
    (sm : Summable b) (pos : ∀ n, max (f n) 0 ≤ b n) :
    (∑' n, max (f n) 0) ≤ ∑' n, b n := by
  have smp : Summable (fun n => max (f n) 0) :=
    sm.of_norm_bounded fun n => by
      rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
      exact pos n
  exact smp.tsum_le_tsum pos sm

set_option maxHeartbeats 650000 in
theorem signSeries (q : History) (j : CubicSite) (b : ℕ → ℝ)
    (sm : Summable b) (h : ∀ n, overlapCost q j n ≤ b n)
    (lt : (∑' n, b n) < -earlyTurn q j) :
    persistentSide q j := by
  have nn (n) : 0 ≤ overlapCost q j n := Real.sqrt_nonneg _
  have fin : Summable (overlapCost q j) :=
    sm.of_norm_bounded fun n => by rw [Real.norm_eq_abs,abs_of_nonneg (nn n)]; exact h n
  have pos (n) : max (late q j n) 0 ≤ b n :=
    (max_le ((le_abs_self _).trans (stepBound q j n)) (nn n)).trans (h n)
  exact outwardTest q j fin ((positiveBound (f:=late q j) sm pos).trans_lt lt)

private theorem geomGap {s L r z : ℝ} (p : 0 < s) (h : L / (1-r) < -z / s) :
    s*L*(1-r)⁻¹ < -z := by
  rw [show s*L*(1-r)⁻¹ = L/(1-r)*s by ring]
  exact (lt_div_iff₀ p).mp h

set_option maxHeartbeats 750000 in
/-- E is the squared mirror mismatch and R the actual local activity.
The test controls the product, including both pulls and displacements. -/
theorem geometricSign (a : Launch) (e : ℝ) {j : CubicSite} (hj : 2 ≤ lateral j)
    {L r : ℝ} (hp : 0 ≤ L) (hr : 0 ≤ r) (lt : r < 1)
    (h : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ n : ℕ,
      let q := along a e j s
      errors (swap j q) q j n * referenceSeries q j n ≤ (s * L * r^n)^2)
    (gap : L / (1-r) < margin a j) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, persistentSide (along a e j s) j := by
  filter_upwards [h,(firstRate a e hj).eventually_const_lt gap,self_mem_nhdsWithin] with s hb hg hs
  have pos : 0 < s := hs
  have sm := hasSum_geometric_of_lt_one hr lt
  apply signSeries _ _ (fun n => s*L*r^n) (sm.mul_left (s*L)).summable
  · intro n
    exact (Real.sqrt_le_sqrt (hb n)).trans_eq (Real.sqrt_sq (by positivity))
  · rw [(sm.mul_left (s*L)).tsum_eq]
    exact geomGap (z:=earlyTurn (along a e j s) j) pos hg

end LightDeflection.Dynamic.Screen
