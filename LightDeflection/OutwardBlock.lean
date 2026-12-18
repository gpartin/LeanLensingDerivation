import LightDeflection.RowFloor
noncomputable section
namespace LightDeflection.Dynamic.Links.Collective
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Only positive increments count against the reserve. -/
def outward (f : ℕ → ℝ) (K n : ℕ) := max (rest f K n) 0

theorem positiveSum (f : ℕ → ℝ) (K N : ℕ) :
    running (rest f K) N ≤ running (outward f K) N :=
  Finset.sum_le_sum fun _ _ => le_max_left _ _

theorem growing (f : ℕ → ℝ) (K : ℕ) : Monotone (running (outward f K)) := by
  intro m n h
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    fun _ _ _ => le_max_right _ _

attribute [local irreducible] along Screen.late window screen margin signedRate

variable (a : Launch) (e : ℝ) (j : CubicSite) (K N : ℕ)

def spent (s : ℝ) := running (outward (Screen.traceAt a e j s) K) N
def cost := running (outward (Screen.slopeAt a e j) K) N

private theorem positiveDiv (x : ℝ) {s : ℝ} (p : 0 < s) :
    max (x/s) 0 = max x 0 / s := by
  rw [div_eq_mul_inv,div_eq_mul_inv,max_mul_of_nonneg _ _ (inv_nonneg.mpr p.le),zero_mul]

theorem spentLimit : Tendsto (fun s => spent a e j K N s / s)
    (𝓝[>] 0) (𝓝 (cost a e j K N)) := by
  unfold cost spent running outward rest
  simp only [Finset.sum_div]
  refine tendsto_finsetSum _ fun i _ => ?_
  have t := (Screen.responseLimit a e j (K+i)).max (tendsto_const_nhds (x:=(0:ℝ)))
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact positiveDiv _ (show 0<s from hs)

private theorem scaled {x y s : ℝ} (hs : 0 < s) (cmp : x/s < -(y/s)) : x < -y := by
  rw [← neg_div] at cmp
  exact (div_lt_div_iff_of_pos_right hs).mp cmp

private theorem negative {x y : ℝ} (h : x < -y) : x+y < 0 := by linarith

/-- A later finite block can fit inside the reserve even if no additional
inward work is credited. One source neighborhood covers all its cutoffs. -/
theorem covered (hj : 2 ≤ lateral j)
    (gap : cost a e j K N < -signedRate a e j K) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ n ≤ N,
      window (along a e j s) (screen j) (K+n+2) 0 sideways < 0 := by
  have cmp := (spentLimit a e j K N).eventually_lt (signedLimit a e j hj K).neg gap
  filter_upwards [cmp,self_mem_nhdsWithin] with s h pos n hn
  have le := (positiveSum (Screen.traceAt a e j s) K n).trans
    (growing (Screen.traceAt a e j s) K hn)
  rw [splitReading,add_comm]
  exact negative (le.trans_lt (scaled (show 0<s from pos) h))

/-- Excess positive work alone rules out this fixed-reserve strategy.
It need not imply reversal because later negative terms were discarded. -/
theorem overspent (hj : 2 ≤ lateral j)
    (gap : -signedRate a e j K < cost a e j K N) :
    ∀ᶠ s : ℝ in 𝓝[>] 0,
      -window (along a e j s) (screen j) (K+2) 0 sideways < spent a e j K N s := by
  have cmp := (signedLimit a e j hj K).neg.eventually_lt (spentLimit a e j K N) gap
  filter_upwards [cmp,self_mem_nhdsWithin] with s h pos
  simp only [← neg_div] at h
  exact (div_lt_div_iff_of_pos_right (show 0<s from pos)).mp h

end LightDeflection.Dynamic.Links.Collective
