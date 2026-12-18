import LightDeflection.ParityTail

/-! Only the outward part needs a uniform estimate in source strength.
The inward part may be large as long as the record converges at each strength. -/
noncomputable section
namespace LightDeflection.Dynamic.Screen
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (a : Launch) (e : ℝ) (j : CubicSite)

def traceAt (s : ℝ) (n : ℕ) := late (along a e j s) j n
def slopeAt (n : ℕ) := deriv (fun s => traceAt a e j s n) 0

theorem sourceOff (n : ℕ) : traceAt a e j 0 n = 0 := by
  have sym : swap j (along a e j 0) = along a e j 0 := by
    funext t
    have m := packetMirror a e (tandem j) (depth j) (b:=lateral j) (s:=0) (Or.inr rfl) t
    rw [tandemSymmetry] at m
    exact m.symm
  have v := tickFlip (along a e j 0) j (n+2)
  rw [sym] at v
  exact eq_zero_of_neg_eq v.symm

theorem responseLimit (n : ℕ) :
    Tendsto (fun s => traceAt a e j s n / s) (𝓝[>] 0) (𝓝 (slopeAt a e j n)) := by
  have ident (s) : traceAt a e j s n =
      window (along a e j s) (screen j) ((n+2)+1) 0 sideways -
      window (along a e j s) (screen j) (n+2) 0 sideways := by
    rw [window,window,Finset.sum_range_succ,add_sub_cancel_left]
    rfl
  have h : DifferentiableAt ℝ (fun s => traceAt a e j s n) 0 := by
    simp_rw [ident]
    exact (windowSmooth a e (tandem j) (depth j) (screen j) ((n+2)+1) 0 sideways).sub
      (windowSmooth a e (tandem j) (depth j) (screen j) (n+2) 0 sideways)
  simpa only [sourceOff,sub_zero,smul_eq_mul,← div_eq_inv_mul,slopeAt] using slopeRight h.hasDerivAt

def outwardRate := ∑' n, max (slopeAt a e j n) 0

/-- A common majorant is required only for the outward part, on one
right neighborhood. At fixed strength the overlap test controls convergence. -/
def controls (B : ℕ → ℝ) : Prop :=
  Summable B ∧ ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ n, max (traceAt a e j s n / s) 0 ≤ B n

private theorem normPositive (x : ℝ) : ‖max x 0‖ = max x 0 :=
  (Real.norm_eq_abs _).trans (abs_of_nonneg (le_max_right _ _))

private theorem positiveDiv (x : ℝ) {s : ℝ} (hs : 0 < s) :
    max (x / s) 0 = max x 0 / s := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx,max_eq_left (div_nonneg hx hs.le)]
  · have hn := le_of_not_ge hx
    rw [max_eq_right hn,max_eq_right (div_nonpos_of_nonpos_of_nonneg hn hs.le),zero_div]

theorem outwardLimit {B : ℕ → ℝ} (h : controls a e j B) :
    Tendsto (fun s => (∑' n, max (traceAt a e j s n) 0) / s)
      (𝓝[>] 0) (𝓝 (outwardRate a e j)) ∧
    Summable (fun n => max (slopeAt a e j n) 0) := by
  let f := fun (s : ℝ) (n : ℕ) => max (traceAt a e j s n / s) 0
  have p (n : ℕ) : Tendsto (fun s => f s n) (𝓝[>] 0) (𝓝 (max (slopeAt a e j n) 0)) :=
    (responseLimit a e j n).max tendsto_const_nhds
  have bound : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ n, ‖f s n‖ ≤ B n := by
    filter_upwards [h.2] with s hs n
    rw [show ‖f s n‖ = f s n from normPositive _]
    exact hs n
  constructor
  · apply (tendsto_tsum_of_dominated_convergence h.1 p bound).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have pos : 0 < s := hs
    simp only [f,positiveDiv _ pos]
    simp only [div_eq_mul_inv,tsum_mul_right]
  · exact h.1.of_norm_bounded fun n =>
      le_of_tendsto (p n).norm (bound.mono fun _ hs => hs n)

private theorem comparePositive {x y s : ℝ} (hs : 0 < s) (h : x / s < y / s) : x < y :=
  (div_lt_div_iff_of_pos_right hs).mp h

set_option maxHeartbeats 850000 in
theorem outwardGap {B : ℕ → ℝ} (hj : 2 ≤ lateral j)
    (h : controls a e j B) (gap : outwardRate a e j < margin a j) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, (∑' n, max (traceAt a e j s n) 0) < -earlyTurn (along a e j s) j := by
  have lt := (outwardLimit a e j h).1.eventually_lt (firstRate a e hj) gap
  filter_upwards [lt,self_mem_nhdsWithin] with s cmp pos
  exact comparePositive (s:=s) pos cmp

private theorem prefixTest (f : ℕ → ℝ) {s z : ℝ} (hs : 0 < s)
    {B : ℕ → ℝ} (sm : Summable B) (h : ∀ n, max (f n / s) 0 ≤ B n)
    (gap : (∑' n, max (f n) 0) < -z) (N : ℕ) :
    z + (∑ n ∈ Finset.range N, f n) < 0 := by
  have pos : Summable (fun n => max (f n) 0) := by
    apply (sm.mul_right s).of_norm_bounded
    intro n
    rw [normPositive]
    have hb := h n
    rw [positiveDiv _ hs] at hb
    exact (div_le_iff₀ hs).mp hb
  have up := (Finset.sum_le_sum (s:=Finset.range N) fun n _ => le_max_left (f n) 0).trans
    (pos.sum_le_tsum _ fun _ _ => le_max_right _ _)
  linarith only [gap,up]

set_option maxHeartbeats 850000 in
/-- One common source interval for *all* cutoff signs. No convergence
of the inward part is required for this assertion. -/
theorem everySign {B : ℕ → ℝ} (hj : 2 ≤ lateral j)
    (h : controls a e j B) (gap : outwardRate a e j < margin a j) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ N, window (along a e j s) (screen j) (N+2) 0 sideways < 0 := by
  filter_upwards [h.2,outwardGap a e j hj h gap,self_mem_nhdsWithin] with s bound small pos N
  rw [through]
  exact prefixTest (traceAt a e j s) (s:=s) pos h.1 bound small N

set_option maxHeartbeats 850000 in
/-- Convergence at each strength is a separate requirement. -/
theorem signedPassage {B : ℕ → ℝ} (hj : 2 ≤ lateral j)
    (finite : ∀ᶠ s : ℝ in 𝓝[>] 0, Summable (overlapCost (along a e j s) j))
    (h : controls a e j B) (gap : outwardRate a e j < margin a j) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, persistentSide (along a e j s) j := by
  filter_upwards [finite,outwardGap a e j hj h gap] with s hs cmp
  exact outwardTest (along a e j s) j hs cmp

end LightDeflection.Dynamic.Screen
