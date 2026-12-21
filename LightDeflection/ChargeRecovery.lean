import LightDeflection.ChargeTurn

noncomputable section
namespace LightDeflection.ChargeRecovery
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Matter
open LightDeflection.MetricTransfer LightDeflection.MixedOnset LightDeflection.ChargeTurn
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 450000
variable {A : Patch} {w : History} {s : ℝ}


/-- The combined response over any finite window. The same signed
normalization and the same background are used throughout. -/
def budget (A : Patch) (w : History) (s : ℝ) (m N : ℕ) :=
  ∑ k ∈ Finset.range N, ChargeTurn.change A w (m+k+1) s

theorem crosses (p : polar (w 0)) (pos : 0 < MixedOnset.initial A w)
    (h : Bath (history s)) (m N : ℕ) :
    0 < ChargeTurn.shift A w s (m+N) ↔
      -(19 * MixedOnset.initial A w) * ChargeTurn.shift A w s m < budget A w s m N := by
  have e := ChargeTurn.window (A:=A) p h m N
  have t : 19 * MixedOnset.initial A w *
      (ChargeTurn.shift A w s (m+N) - ChargeTurn.shift A w s m) = budget A w s m N := by
    rw [e]
    unfold budget
    field_simp
  rw [← t,mul_sub,neg_mul]
  have b : 0 < 19 * MixedOnset.initial A w := by positivity
  constructor
  · intro h0
    linarith only [mul_pos b h0]
  · intro h0
    by_contra! g
    linarith only [mul_nonpos_of_nonneg_of_nonpos b.le g,h0]

/-- No common source neighborhood across infinitely many horizons
is assumed. This gives a weak response test at each finite horizon. -/
theorem windowSlope (p : polar (w 0)) (m N : ℕ) :
    HasDerivAt (fun s => ChargeTurn.shift A w s (m+N) - ChargeTurn.shift A w s m)
      (((1/19) / MixedOnset.initial A w) *
       ∑ k ∈ Finset.range N, ChargeTurn.slope A w (m+k+1)) 0 := by
  have d : HasDerivAt (fun s => budget A w s m N)
      (∑ k ∈ Finset.range N, ChargeTurn.slope A w (m+k+1)) 0 :=
    HasDerivAt.fun_sum (fun k _ => ChargeTurn.derivative (A:=A) (w:=w) (m+k+1))
  apply (d.const_mul ((1/19) / MixedOnset.initial A w)).congr_of_eventuallyEq
  filter_upwards [environment] with s h
  exact ChargeTurn.window p h.1 m N

/-- An inward current with a positive but summable tail need not
cross the control. Compare each new transfer to the first loss. -/
theorem beats (p : polar (w 0)) (q : polar (w 1)) (pos : 0 < MixedOnset.initial A w)
    (n : ℕ) (a b : ℝ) (gain : 0 < a * ChargeTurn.slope A w (n+1) +
      b * MixedOnset.coefficient A w) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, b * (-ChargeTurn.shift A w s 2) <
      a * (ChargeTurn.shift A w s (n+1) - ChargeTurn.shift A w s n) := by
  have d := (((ChargeTurn.derivative (A:=A) (w:=w) (n+1)).const_mul a).add
    ((ChargeTurn.second (A:=A) (w:=w)).const_mul b)).neg
  filter_upwards [ChargeTurn.decreases d
    (by simp only [Pi.neg_apply,Pi.add_apply,ChargeTurn.zero,mul_zero,add_zero,neg_zero])
    (neg_neg_of_pos gain),environment.filter_mono nhdsWithin_le_nhds] with s g hs
  change -(a * ChargeTurn.change A w (n+1) s + b * ChargeTurn.change A w 2 s) < 0 at g
  have e := ChargeTurn.step (A:=A) p hs.1 1
  have one : ChargeTurn.shift A w s 1 = 0 := sub_eq_zero.mpr (positionOne p q A hs.1)
  rw [one,sub_zero] at e
  have t := mul_pos (show 0 < (1/19) / MixedOnset.initial A w by positivity)
    (neg_neg_iff_pos.mp g)
  rw [mul_add,mul_left_comm _ a,mul_left_comm _ b,← ChargeTurn.step (A:=A) p hs.1 n,← e] at t
  rw [mul_neg]
  linarith only [t]

def recovered (x : ℕ → ℝ) : Prop :=
  x 2 < x 3 ∧ x 3 < 0 ∧
  (-x 2)/2 < x 4 ∧ x 4 < x 5 ∧ 5*(-x 2)/2 < x 5 ∧ 2*(-x 2) < x 5 - x 4

theorem recovery (p : polar (w 0)) (q : polar (w 1)) (pos : 0 < MixedOnset.initial A w)
    (out : MixedOnset.coefficient A w < 0)
    (lo : -(200 * ChargeTurn.slope A w 3 + MixedOnset.coefficient A w) < 0)
    (hi : 16 * ChargeTurn.slope A w 3 + MixedOnset.coefficient A w < 0)
    (four : 0 < 2 * ChargeTurn.slope A w 4 + 3 * MixedOnset.coefficient A w)
    (five : 0 < ChargeTurn.slope A w 5 + 2 * MixedOnset.coefficient A w) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, recovered (ChargeTurn.shift A w s) := by
  filter_upwards [partialReturn p q pos out lo hi, beats p q pos 3 2 3 four,
    beats p q pos 4 1 2 (by rw [one_mul]; exact five)] with s h u v
  rw [one_mul] at v
  norm_num only [Nat.reduceAdd] at u v
  refine ⟨h.1,h.2.1,?_,?_,?_,v⟩ <;> linarith only [h.1,h.2.1,u,v]

/-- Downward changes of the source-induced current. Count each
adverse increment once. Positive increments need no bound. -/
def drag (f : ℕ → ℝ) (N : ℕ) :=
  ∑ k ∈ Finset.range N, max (f (5+k) - f (5+k+1)) 0

theorem remaining (f : ℕ → ℝ) (N : ℕ) :
    f 5 - drag f N ≤ f (5+N) := by
  induction N with
  | zero => simp [drag]
  | succ N ih =>
    have e : drag f (N+1) = drag f N + max (f (5+N) - f (5+N+1)) 0 :=
      Finset.sum_range_succ _ _
    rw [e,← Nat.add_assoc]
    linarith only [ih,le_max_left (f (5+N) - f (5+N+1)) (0:ℝ)]

theorem dragMono (f : ℕ → ℝ) {k N : ℕ} (le : k ≤ N) : drag f k ≤ drag f N :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono le)
    (fun _ _ _ => le_max_right _ _)

/-- At a fixed source, one bound on total adverse current variation
suffices for the entire window. It can be applied for arbitrary N
if the bound is uniform. No relaunch or fixed peak is required. -/
theorem protectedWindow (p : polar (w 0)) (q : polar (w 1))
    (pos : 0 < MixedOnset.initial A w) (h : Bath (history s))
    (r : recovered (ChargeTurn.shift A w s)) (N : ℕ)
    (budgetOk : drag (fun k => ChargeTurn.change A w k s) N ≤
      2 * (-ChargeTurn.change A w 2 s)) :
    ∀ k < N, 0 < ChargeTurn.shift A w s (5+k) ∧
      ChargeTurn.shift A w s (5+k) < ChargeTurn.shift A w s (5+k+1) := by
  let f := fun k => ChargeTurn.change A w k s
  let x := ChargeTurn.shift A w s
  let c := (1/19) / MixedOnset.initial A w
  have pc : 0 < c := by unfold c; positivity
  have stepEq (n : ℕ) : x (n+1) - x n = c * f (n+1) := ChargeTurn.step p h n
  have e : x 1 = 0 := sub_eq_zero.mpr (positionOne p q A h)
  have start : x 2 = c * f 2 := by simpa only [e,sub_zero] using stepEq 1
  have jump : 2*(-x 2) < x 5-x 4 := r.2.2.2.2.2
  rw [start,stepEq 4] at jump
  have margin : 2 * (-f 2) < f 5 := by
    apply (mul_lt_mul_iff_right₀ pc).mp
    rw [mul_left_comm,mul_neg]
    exact jump
  have live (j : ℕ) (hj : j ≤ N) : 0 < f (5+j) := by
    have a : drag f j ≤ 2 * (-f 2) := (dragMono f hj).trans budgetOk
    exact lt_of_lt_of_le (sub_pos.mpr (a.trans_lt margin)) (remaining f j)
  have next (j : ℕ) (hj : j < N) : x (5+j) < x (5+j+1) := by
    apply sub_pos.mp
    rw [stepEq]
    exact mul_pos pc (live (j+1) hj)
  have inward : 0 < x 5 := by
    have a : x 2 < x 3 := r.1
    have b : x 3 < 0 := r.2.1
    have d : 5*(-x 2)/2 < x 5 := r.2.2.2.2.1
    linarith only [a,b,d]
  have past (k : ℕ) (hk : k ≤ N) : 0 < x (5+k) := by
    induction k with
    | zero => exact inward
    | succ k ih => exact (ih (by omega)).trans (next k hk)
  intro k hk
  exact ⟨past k hk.le,next k hk⟩

end LightDeflection.ChargeRecovery
