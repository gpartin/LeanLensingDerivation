import LightDeflection.CutoffCrossing
noncomputable section
namespace LightDeflection.Dynamic.Links.Collective
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

attribute [local irreducible] along screen window Screen.late signedRate upper

private theorem above {x y : ℝ} (h : 0 < x+y) : -x < y := by linarith
private theorem below {x y : ℝ} (h : x+y < 0) : y < -x := by linarith

/-- A positive reading at the endpoint defeats every signed upper estimate
which would keep the running total negative through that endpoint. -/
theorem mustExceed (q : History) (j : CubicSite) (K n : ℕ)
    (cross : 0 < window q (screen j) (K+n+2) 0 sideways)
    (u : ℕ → ℝ) (dominates : ∀ i < n, rest (Screen.late q j) K i ≤ u i) :
    -window q (screen j) (K+2) 0 sideways < running u n := by
  rw [splitReading] at cross
  have le : running (rest (Screen.late q j) K) n ≤ running u n :=
    Finset.sum_le_sum fun i hi => dominates i (Finset.mem_range.mp hi)
  exact (above cross).trans_le le

/-- Applies even to source-dependent row choices, at every earlier cutoff.
This is a finite obstruction, independent of convergence at infinity. -/
theorem noEarlierReserve (a : Launch) (e : ℝ) (j : CubicSite) (hj : 2 ≤ lateral j)
    (data : blockData a e j) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ K ≤ 20, ∀ p : ℕ → Choice,
      -window (along a e j s) (screen j) (K+2) 0 sideways <
        running (rest (upper (along a e j s) j p) K) (20-K) := by
  have pos := lt_trans (mul_pos (by norm_num : (0:ℝ)<623452) (marginPos a hj))
    (fourBudget a e j data).2.2.1
  filter_upwards [(signedLimit a e j hj 20).eventually (lt_mem_nhds pos),
    self_mem_nhdsWithin] with s h hs K le p
  have u := (lt_div_iff₀ (show 0<s from hs)).mp h
  rw [zero_mul] at u
  have free : Stage1.FreelyEvolves Wave.tick (along a e j s) := by
    unfold along
    exact (initial a e (tandemTip j) s).free
  apply mustExceed
  · rw [Nat.add_sub_of_le le]
    exact u
  · intro i _
    exact (bothBounds _ j p free (K+i)).2

/-- To finish with a negative final reading after a positive cutoff,
the *signed* remaining work must be strictly more inward than that surplus. -/
theorem recoveryNecessary (q : History) (j : CubicSite) (K : ℕ) (z : ℝ)
    (h : passed q (screen j) sideways z) (inward : z < 0) :
    ∀ᶠ n in atTop, running (rest (Screen.late q j) K) n <
      -window q (screen j) (K+2) 0 sideways := by
  unfold passed at h
  have t := (tendsto_add_atTop_iff_nat (K+2)).mpr h
  filter_upwards [t.eventually (gt_mem_nhds inward)] with n neg
  change window q (screen j) (n+(K+2)) 0 sideways < 0 at neg
  rw [show n+(K+2)=K+n+2 by omega,splitReading] at neg
  exact below neg

end LightDeflection.Dynamic.Links.Collective
