import LightDeflection.PulsePower
noncomputable section
namespace LightDeflection.Dynamic.Links.Collective
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (a : Launch) (e : ℝ) (j : CubicSite)

def signedRate (N : ℕ) := -margin a j + ∑ n ∈ Finset.range N, Screen.slopeAt a e j n

attribute [local irreducible] along screen earlyTurn window Screen.late cap margin

theorem signedLimit (hj : 2 ≤ lateral j) (N : ℕ) :
    Tendsto (fun s => window (along a e j s) (screen j) (N+2) 0 sideways / s)
      (𝓝[>] 0) (𝓝 (signedRate a e j N)) := by
  simp only [Screen.through,add_div,Finset.sum_div,signedRate]
  refine Tendsto.add ?_ (tendsto_finsetSum _ fun n _ => Screen.responseLimit a e j n)
  simpa only [neg_div,neg_neg] using (firstRate a e hj).neg

theorem finiteSigns (hj : 2 ≤ lateral j) (K : ℕ)
    (h : ∀ N ≤ K, signedRate a e j N < 0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ N ≤ K, window (along a e j s) (screen j) (N+2) 0 sideways < 0 := by
  induction K with
  | zero =>
    filter_upwards [(signedLimit a e j hj 0).eventually (gt_mem_nhds (h 0 le_rfl)),
      self_mem_nhdsWithin] with s u p N hn
    have : N = 0 := by omega
    subst N
    exact neg_of_div_neg_left u (show 0 ≤ s from le_of_lt p)
  | succ K ih =>
    filter_upwards [ih (fun n hn => h n (by omega)),
      (signedLimit a e j hj (K+1)).eventually (gt_mem_nhds (h _ le_rfl)),
      self_mem_nhdsWithin] with s v u p N hn
    rcases hn.eq_or_lt with rfl|lt
    · exact neg_of_div_neg_left u (show 0 ≤ s from le_of_lt p)
    · exact v N (by omega)

private theorem strong {x y z c : ℝ} (h : Shares (-x) (-y))
    (b : |z-2*y| ≤ c) (k : z < -4*(-x)) :
    z < 0 ∧ x+z < 0 ∧ 21*(-x) < 10*c := by
  have low := (abs_le.mp b).1
  refine ⟨?_,?_,?_⟩ <;> linarith only [h.1,h.2,k,low]

private theorem scale {s x z : ℝ} (p : 0 < s) (k : z/s < -4*(x/s)) : z < -4*x := by
  rw [← mul_div_assoc] at k
  exact (div_lt_div_iff_of_pos_right p).mp k

/-- A sufficiently strong inward response itself defeats every unsigned
third-update test with α = 0, even for source-dependent row choices. -/
theorem strongThird (hj : 2 ≤ lateral j) (h : Screen.slopeAt a e j 0 < -4*margin a j) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, Screen.traceAt a e j s 0 < 0 ∧
      window (along a e j s) (screen j) 3 0 sideways < 0 ∧
      ∀ β μ : ℝ, 21*(-earlyTurn (along a e j s) j) < 10*cap (along a e j s) j 0 0 β μ := by
  have cmp := (Screen.responseLimit a e j 0).eventually_lt ((firstRate a e hj).const_mul (-4)) h
  filter_upwards [cmp,measuredShares a e (tandemTip j) hj,self_mem_nhdsWithin] with s k sh pos
  have free : Stage1.FreelyEvolves Wave.tick (along a e j s) := by
    unfold along
    exact (initial a e (tandemTip j) s).free
  have u : Shares (-earlyTurn (along a e j s) j) (-halfScreen (along a e j s) (screen j) sideways 2) := by
    unfold along
    exact sh.1
  have t (β μ : ℝ) := centeredBound (along a e j s) j 0 0 β μ free
  simp only [center,sub_zero,mul_one,directAt,zero_add] at t
  have v (β μ : ℝ) := strong u (t β μ) (scale (show 0<s from pos) k)
  have w := Screen.through (along a e j s) j 1
  rw [Finset.sum_range_one] at w
  have w3 : window (along a e j s) (screen j) 3 0 sideways = _ := w
  rw [w3]
  exact ⟨(v 0 0).1,(v 0 0).2.1,fun β μ => (v β μ).2.2⟩

end LightDeflection.Dynamic.Links.Collective
