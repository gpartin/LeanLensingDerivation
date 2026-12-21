import LightDeflection.NativeFalloff
import LightDeflection.WeakBound

/-! What the one-factor work has to supply. This is the six-site contrast,
not an identification with an asymptotic ray. -/
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

def instrument (a : Launch) (e : ℝ) (j : CubicSite) :=
  trial a e (tandem j) j (tandemSymmetry j)

def sideRecord (a : Launch) (e : ℝ) (j : CubicSite) :=
  recordAt (instrument a e j) 0 sideways

def forwardRecord (a : Launch) (e : ℝ) (j : CubicSite) :=
  recordAt (instrument a e j) 0 forward

def brightness (a : Launch) (e : ℝ) (j : CubicSite) :=
  collected (forwardRecord a e j) 0

def totalAngle (a : Launch) (e : ℝ) (j : CubicSite) (s : ℝ) :=
  Real.arctan (ratio (instrument a e j) 0 s)

def oneFactorRate (a : Launch) (e : ℝ) (j : CubicSite) (N : ℕ) :=
  deriv (fun s => sideRecord a e j s (N+2)) 0 + margin a j

variable (a : Launch) (e : ℝ) {j : CubicSite}

/-- Take the weak limit at *fixed* cutoff. Both-factor changes make
exactly zero contribution to the resulting first variation. -/
theorem oneFactorLimit (hj : 2 ≤ lateral j) (N : ℕ) :
    Tendsto (fun s => correction a e j s N / s) (𝓝[>] 0) (𝓝 (oneFactorRate a e j N)) := by
  have d : DifferentiableAt ℝ (fun s => sideRecord a e j s (N+2)) 0 :=
    contrastSmooth _ _ _ _ _ _ _ _
  have z : sideRecord a e j 0 (N+2) = 0 := zeroSide _ _ _
  have t := slopeRight d.hasDerivAt
  simp only [z,sub_zero,smul_eq_mul,← div_eq_inv_mul] at t
  have h := t.add (firstRate a e hj)
  have p := (finiteQuadratic a e j N).small
  have lo := h.sub p
  have hi := h.add p
  rw [sub_zero] at lo
  rw [add_zero] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  all_goals
    filter_upwards [self_mem_nhdsWithin] with s hs
    have bs := abs_le.mp (totalError (along a e j s) (referenceBalanced a e j) N)
    have same : sideRecord a e j s (N+2) = window (along a e j s) (screen j) (N+2) 0 sideways :=
      transverseOnly _ _ _ _ _ _ _ _
    rw [same,← add_div]
  · rw [← sub_div,div_le_div_iff_of_pos_right (show 0 < s from hs)]
    unfold correction penalty
    linarith only [bs.2]
  · rw [← add_div,div_le_div_iff_of_pos_right (show 0 < s from hs)]
    unfold correction penalty
    linarith only [bs.1]

/-- Limit of finite one-factor rates, when the response tail is controlled. -/
def lateLinear (a : Launch) (e : ℝ) (j : CubicSite) :=
  sensitivitySum (sideRecord a e j) + margin a j

theorem lateLimit {B : ℕ → ℝ} (h : Tail (sideRecord a e j) B) :
    Tendsto (oneFactorRate a e j) atTop (𝓝 (lateLinear a e j)) := by
  let U := sideRecord a e j
  have d (n) : DifferentiableAt ℝ (fun s => U s n) 0 := contrastSmooth _ _ _ _ _ _ _ _
  have sum := (longWindow (instrument a e j) 0 sideways h).2.2
  have t : Tendsto (fun N => deriv (fun s => U s N) 0) atTop (𝓝 (sensitivitySum U)) := by
    apply sum.hasSum.tendsto_sum_nat.congr'
    filter_upwards with N
    have eq (n : ℕ) : deriv (fun s => sample U s n) 0 =
        deriv (fun s => U s (n+1)) 0 - deriv (fun s => U s n) 0 :=
      ((d (n+1)).hasDerivAt.sub (d n).hasDerivAt).deriv
    change (∑ n ∈ Finset.range N, deriv (fun s => sample U s n) 0) = _
    simp_rw [eq]
    rw [Finset.sum_range_sub (fun n => deriv (fun s => U s n) 0)]
    have zero : (fun s => U s 0) = fun _ => 0 := by
      funext s
      simp [U,sideRecord,recordAt,contrast,window]
    rw [zero,deriv_const,sub_zero]
  exact (t.comp (tendsto_add_atTop_nat 2)).add_const (margin a j)

/-- The screen angle's derivative, provided both detector totals exist
with the summable response control already used for completeResponse. -/
theorem totalSlope {B C : ℕ → ℝ} (h : Tail (sideRecord a e j) B)
    (k : Tail (forwardRecord a e j) C) (pos : 0 < brightness a e j) :
    deriv (totalAngle a e j) 0 = (lateLinear a e j - margin a j) / brightness a e j := by
  have d : HasDerivAt (ratio (instrument a e j) 0)
      (sensitivitySum (sideRecord a e j) / brightness a e j) 0 :=
    (completeResponse (instrument a e j) 0 h k pos).1
  have z : ratio (instrument a e j) 0 0 = 0 := by simp [ratio,collected,sample,zeroSide]
  have r := (Real.hasDerivAt_arctan _).comp 0 d
  unfold totalAngle lateLinear
  simpa [Function.comp_def,z] using r.deriv


theorem exactFour {B C : ℕ → ℝ} (h : Tail (sideRecord a e j) B)
    (k : Tail (forwardRecord a e j) C) (pos : 0 < brightness a e j) :
    deriv (totalAngle a e j) 0 = -4 * mu / impact j ↔
      lateLinear a e j = margin a j - 4 * mu / impact j * brightness a e j := by
  rw [totalSlope a e h k pos,div_eq_iff pos.ne', neg_mul,neg_div,neg_mul]
  constructor <;> intro he <;> linarith only [he]

theorem marginDecay :
    Tendsto (fun j => impact j * margin a j) cofinite (𝓝 0) := by
  have h := impactDecay.const_mul (-(unitScale a))
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards with j
  unfold margin
  ring

/-- No ansatz for the strength of the leading term. The full coefficient c
is equivalent to a particular *late* work limit. Strength first, then
cutoff (using Tail), then impact. The detector travels with the launch. -/
theorem coefficientIff (J : ℕ → CubicSite)
    (grow : Tendsto (fun n => impact (J n)) atTop atTop)
    {B C : ℕ → ℕ → ℝ}
    (h : ∀ n, Tail (sideRecord a e (J n)) (B n))
    (k : ∀ n, Tail (forwardRecord a e (J n)) (C n))
    (pos : ∀ n, 0 < brightness a e (J n))
    {S : ℝ} (p : 0 < S)
    (bright : Tendsto (fun n => brightness a e (J n)) atTop (𝓝 S)) (c : ℝ) :
    Tendsto (fun n => impact (J n) * deriv (totalAngle a e (J n)) 0 / mu)
      atTop (𝓝 c) ↔
    Tendsto (fun n => impact (J n) * lateLinear a e (J n)) atTop (𝓝 (c * mu * S)) := by
  have far : Tendsto J atTop cofinite := by
    intro U hU
    have hf : (Uᶜ : Set CubicSite).Finite := hU
    obtain ⟨R,hR⟩ := (hf.image impact).bddAbove
    change ∀ᶠ n in atTop, J n ∈ U
    filter_upwards [grow.eventually (eventually_gt_atTop R)] with n hn
    by_contra hu
    exact (not_le.mpr hn) (hR ⟨J n,hu,rfl⟩)
  have van := (marginDecay a).comp far
  have m := mu_pos.ne'
  constructor
  · intro t
    have u := ((t.mul_const mu).mul bright).add van
    rw [add_zero] at u
    apply u.congr'
    filter_upwards with n
    simp only [Function.comp_def,totalSlope a e (h n) (k n) (pos n)]
    have pm := (pos n).ne'
    field_simp
    ring
  · intro t
    have u := ((t.sub van).div bright p.ne').div_const mu
    rw [sub_zero,mul_div_cancel_right₀ _ p.ne',mul_div_cancel_right₀ _ m] at u
    apply u.congr'
    filter_upwards with n
    simp only [Pi.div_apply,Function.comp_def,totalSlope a e (h n) (k n) (pos n)]
    ring

end LightDeflection.Dynamic
