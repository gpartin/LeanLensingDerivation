import LightDeflection.Native

/-! Exact discrete integration of a difference of two freely evolving fields. -/
noncomputable section
namespace LightDeflection.Dynamic.Memory
open Filter Topology

def speed (x : ℕ → ℂ) (n : ℕ) := x (n+1) - x n
def Driven (x f : ℕ → ℂ) := ∀ n, speed (speed x) n = f n
def impulse (f : ℕ → ℂ) (N : ℕ) := ∑ n ∈ Finset.range N, f n
def moment (f : ℕ → ℂ) (N : ℕ) := ∑ n ∈ Finset.range N, ((n:ℂ)+1) * f n

variable {x f : ℕ → ℂ}

theorem memory (h : Driven x f) (n : ℕ) :
    speed x n = speed x 0 + impulse f n ∧
    x n = x 0 + (n:ℂ) * speed x n - moment f n := by
  induction n with
  | zero => simp [impulse,moment]
  | succ n ih =>
    have a : speed x (n+1) = speed x n + f n := by
      rw [← h n]
      change _ = _ + (speed x (n+1) - speed x n)
      abel
    constructor
    · rw [a,ih.1,impulse,impulse,Finset.sum_range_succ,add_assoc]
    · rw [a,Nat.cast_succ,moment,Finset.sum_range_succ]
      have w : x (n+1) = x n + speed x n := by unfold speed; abel
      rw [w,ih.2,moment]
      ring

private theorem backwards {u : ℕ → ℂ} {B : ℕ → ℝ}
    (gone : Tendsto u atTop (𝓝 0)) (small : Tendsto B atTop (𝓝 0))
    (step : ∀ n, ‖speed u n‖ ≤ B n - B (n+1)) (n : ℕ) : ‖u n‖ ≤ B n := by
  have h : Antitone (fun k => B k - ‖u k‖) := by
    apply antitone_nat_of_succ_le
    intro k
    have tri := (norm_sub_norm_le (u k) (u (k+1))).trans
      ((norm_sub_rev _ _).le.trans (step k))
    linarith only [tri]
  have l := small.sub gone.norm
  rw [norm_zero,sub_zero] at l
  have ev : ∀ᶠ k in atTop, B k - ‖u k‖ ≤ B n - ‖u n‖ := eventually_atTop.2 ⟨n,fun k hk => h hk⟩
  exact sub_nonneg.mp (le_of_tendsto l ev)

theorem speedGone (g : Tendsto x atTop (𝓝 0)) :
    Tendsto (speed x) atTop (𝓝 0) := by
  change Tendsto (fun n => x (n+1) - x n) _ _
  simpa only [sub_zero] using ((tendsto_add_atTop_iff_nat 1).mpr g).sub g

variable {D r : ℝ}

theorem envelope (h : Driven x f) (gone : Tendsto x atTop (𝓝 0))
    (hr : 0 ≤ r) (lt : r < 1)
    (force : ∀ n, ‖f n‖ ≤ D * (1-r)^2 * r^n) (n : ℕ) :
    ‖x n‖ ≤ D * r^n := by
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one hr lt
  have v : ∀ n, ‖speed x n‖ ≤ D * (1-r) * r^n := by
    refine backwards (speedGone gone) (by simpa using lim.const_mul (D * (1-r))) ?_
    intro k
    rw [h k,pow_succ]
    exact (force k).trans_eq (by ring)
  refine backwards gone (by simpa using lim.const_mul D) ?_ n
  intro k
  rw [pow_succ]
  exact (v k).trans_eq (by ring)

/-- This bound is relative to the first kick and begins at onset. -/
theorem slowKick (h : Driven x f) (z : x 0 = 0) (w : x 1 = 0)
    (p : x 2 ≠ 0) (gone : Tendsto x atTop (𝓝 0)) :
    ∃ n : ℕ, 0 < n ∧ ‖x 2‖ * (3/5:ℝ)^n < ‖f n‖ := by
  by_contra! hh
  have bound (n) : ‖f n‖ ≤ ‖x 2‖ * (3/5:ℝ)^n := by
    cases n with
    | zero => rw [← h 0]; simp [speed,z,w]
    | succ m => exact hh _ (Nat.succ_pos _)
  have a : ‖x 3‖ ≤ ‖x 2‖ / (1-3/5)^2 * (3/5:ℝ)^3 := by
    refine envelope h gone (by norm_num) (by norm_num) ?_ 3
    intro n
    rw [div_mul_cancel₀ _ (by norm_num : ((1:ℝ)-3/5)^2 ≠ 0)]
    exact bound n
  have eq : x 2 + x 2 = x 3 - f 1 := by
    rw [← h 1]
    simp only [speed,show 1+1+1 = 3 by rfl,show 1+1 = 2 by rfl,w]
    abel
  have l := norm_sub_le (x 3) (f 1)
  rw [← eq,← two_smul ℝ,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)] at l
  have one := bound 1
  have pp : 0 < ‖x 2‖ := norm_pos_iff.mpr p
  norm_num at a one
  linarith only [l,a,one,pp]

/-- Two cancellations characterize fading under a geometric acceleration
bound. They use the signed complex kicks, not their absolute values. -/
theorem fadeIff (h : Driven x f) (z : x 0 = 0) (w : x 1 = 0)
    (hr : 0 ≤ r) (lt : r < 1) (force : ∀ n, ‖f n‖ ≤ D * (1-r)^2 * r^n) :
    Tendsto x atTop (𝓝 0) ↔
      Tendsto (impulse f) atTop (𝓝 0) ∧ Tendsto (moment f) atTop (𝓝 0) := by
  have v : speed x = impulse f := by
    funext n
    rw [(memory h n).1,show speed x 0 = 0 by simp [speed,z,w],zero_add]
  have small (g : Tendsto (speed x) atTop (𝓝 0)) :
      Tendsto (fun n : ℕ => (n:ℂ) * speed x n) atTop (𝓝 0) := by
    have lim := tendsto_pow_atTop_nhds_zero_of_lt_one hr lt
    have b : ∀ n, ‖speed x n‖ ≤ D * (1-r) * r^n := by
      refine backwards g (by simpa using lim.const_mul (D * (1-r))) ?_
      intro k
      rw [h k,pow_succ]
      exact (force k).trans_eq (by ring)
    have u := (tendsto_pow_const_mul_const_pow_of_lt_one 1 hr lt).const_mul (D*(1-r))
    simp only [pow_one,mul_zero] at u
    refine squeeze_zero_norm (fun n => ?_) u
    rw [norm_mul,Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left (b n) (Nat.cast_nonneg n)).trans_eq (by ring)
  rw [← v]
  constructor
  · intro g
    refine ⟨speedGone g,?_⟩
    have y := (small (speedGone g)).sub g
    rw [sub_zero] at y
    apply y.congr'
    filter_upwards with n
    have hn := (memory h n).2
    rw [z,zero_add] at hn
    exact sub_eq_iff_eq_add.mpr (by rw [hn]; abel)
  · rintro ⟨u,t⟩
    have y := (small u).sub t
    rw [sub_zero] at y
    apply y.congr'
    filter_upwards with n
    simpa only [z,zero_add] using (memory h n).2.symm

end LightDeflection.Dynamic.Memory
