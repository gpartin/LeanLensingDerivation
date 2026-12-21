import LightDeflection.SignedResponse
noncomputable section
namespace LightDeflection.Dynamic.Links.Collective
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Start the remaining estimate after K signed terms. -/
def rest (f : ℕ → ℝ) (K : ℕ) (n : ℕ) := f (K+n)

attribute [local irreducible] window screen earlyTurn Screen.late lower upper along signedRate

theorem splitReading (q : History) (j : CubicSite) (K n : ℕ) :
    window q (screen j) (K+n+2) 0 sideways =
      window q (screen j) (K+2) 0 sideways + running (rest (Screen.late q j) K) n := by
  rw [Screen.through,Screen.through,Finset.sum_range_add,add_assoc]
  rfl

private theorem addNeg {x y t : ℝ} (gap : x < -t) (u : y ≤ t) : x+y < 0 := by
  linarith

theorem afterPrefix (q : History) (j : CubicSite) (p : ℕ → Choice)
    (h : Stage1.FreelyEvolves Wave.tick q) (K : ℕ) (A B z : ℝ)
    (early : ∀ N ≤ K, window q (screen j) (N+2) 0 sideways < 0)
    (gap : window q (screen j) (K+2) 0 sideways < -B)
    (bounds : ∀ n, A ≤ running (rest (lower q j p) K) n ∧
      running (rest (upper q j p) K) n ≤ B)
    (lim : Tendsto (running (rest (upper q j p) K)) atTop (𝓝 z)) :
    persistentSide q j := by
  have box (n : ℕ) : rest (lower q j p) K n ≤ rest (Screen.late q j) K n ∧
      rest (Screen.late q j) K n ≤ rest (upper q j p) K n := bothBounds q j p h (K+n)
  obtain ⟨mid,t,k,hi⟩ := squeezeRecord box bounds lim
  constructor
  · refine ⟨window q (screen j) (K+2) 0 sideways + t,?_,addNeg gap hi⟩
    unfold passed
    apply (tendsto_add_atTop_iff_nat (K+2)).mp
    apply (k.const_add (window q (screen j) (K+2) 0 sideways)).congr'
    exact Eventually.of_forall fun n => by
      dsimp only
      rw [show n+(K+2)=K+n+2 by omega,splitReading]
  · intro N
    rcases le_total N K with l|r
    · exact early N l
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le r
    rw [splitReading]
    exact addNeg gap (mid n).2

/-- Only the upper tail needs a bound uniform in source strength.
The lower floor, row choices and limiting value may depend on strength. -/
theorem signedTail (a : Launch) (e : ℝ) (j : CubicSite) (hj : 2 ≤ lateral j)
    (K : ℕ) (T : ℝ) (early : ∀ N ≤ K, signedRate a e j N < 0)
    (gap : signedRate a e j K < -T)
    (tail : ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ (p : ℕ → Choice) (A z : ℝ),
      (∀ n, A ≤ running (rest (lower (along a e j s) j p) K) n ∧
        running (rest (upper (along a e j s) j p) K) n ≤ T*s) ∧
      Tendsto (running (rest (upper (along a e j s) j p) K)) atTop (𝓝 z)) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, persistentSide (along a e j s) j := by
  filter_upwards [finiteSigns a e j hj K early,
    (signedLimit a e j hj K).eventually (gt_mem_nhds gap),tail,self_mem_nhdsWithin]
    with s pre h t pos
  obtain ⟨p,A,z,b,l⟩ := t
  have free : Stage1.FreelyEvolves Wave.tick (along a e j s) := by
    unfold along
    exact (initial a e (tandemTip j) s).free
  apply afterPrefix _ j p free K A (T*s) z pre _ b l
  rw [← neg_mul]
  exact (div_lt_iff₀ (show 0<s from pos)).mp h

/-- A single positive cumulative slope disproves persistence for
all sufficiently weak positive sources in this preparation. -/
theorem reversal (a : Launch) (e : ℝ) (j : CubicSite) (hj : 2 ≤ lateral j)
    (K : ℕ) (h : 0 < signedRate a e j K) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ¬ persistentSide (along a e j s) j := by
  filter_upwards [(signedLimit a e j hj K).eventually (lt_mem_nhds h),self_mem_nhdsWithin]
    with s u p claim
  have v := (lt_div_iff₀ (show 0<s from p)).mp u
  rw [zero_mul] at v
  exact (claim.2 K).not_gt v

end LightDeflection.Dynamic.Links.Collective
