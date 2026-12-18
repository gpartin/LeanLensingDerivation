import LightDeflection.NativeCap
import LightDeflection.PulseBudget
noncomputable section
namespace LightDeflection.Dynamic.Links.Collective
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (a : Launch) (e : ℝ) (j : CubicSite) (β μ : ℕ → ℝ)

def rate (n : ℕ) := firstOrder (along a e j) j n (useFull n) (β n) (μ n)
def terms (s : ℝ) := allowance (along a e j s) j β μ

theorem fixedLimit (K : ℕ) :
    Tendsto (fun s => running (terms a e j β μ s) K / s) (𝓝[>] 0)
      (𝓝 (running (rate a e j β μ) K)) := by
  simp only [running,Finset.sum_div]
  exact tendsto_finsetSum _ fun n _ => launchLimit a e j n (useFull n) (β n) (μ n)

private theorem rescale {u x t s : ℝ} (p : 0 < s)
    (h : 10*(u/s + t) < 21*(x/s)) : 10*(u+t*s) ≤ 21*x := by
  have k := mul_lt_mul_of_pos_right h p
  rw [mul_assoc,mul_assoc,add_mul,div_mul_cancel₀ _ p.ne',div_mul_cancel₀ _ p.ne'] at k
  exact k.le

attribute [local irreducible] terms rate earlyTurn along screen running

/-- T bounds only the portion of the field estimate beyond K.
The first K terms are controlled by their zero-source derivatives. -/
theorem tailTest (hj : 2 ≤ lateral j) (K : ℕ) (T : ℝ)
    (small : 10*(running (rate a e j β μ) K + T) < 21*margin a j)
    (tail : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ n, K ≤ n →
      running (terms a e j β μ s) n - running (terms a e j β μ s) K ≤ T*s) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, persistentSide (along a e j s) j := by
  have k := (((fixedLimit a e j β μ K).add_const T).const_mul 10).eventually_lt
    ((firstRate a e hj).const_mul 21) small
  filter_upwards [k,tail,measuredShares a e (tandemTip j) hj,self_mem_nhdsWithin]
    with s cmp endAt sh pos
  have free : Stage1.FreelyEvolves Wave.tick (along a e j s) := by
    unfold along; exact (initial a e (tandemTip j) s).free
  have hq : Shares (-earlyTurn (along a e j s) j)
      (-halfScreen (along a e j s) (screen j) sideways 2) := by
    unfold along; exact sh.1
  have g := rescale (show 0 < s from pos) cmp
  apply allCutoffs j β μ free hq (running (terms a e j β μ s) K + T*s) _ g
  intro n
  have le : running (terms a e j β μ s) n ≤ running (terms a e j β μ s) (max K n) := by
    unfold running terms
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_right K n))
      fun m _ _ => (abs_nonneg _).trans (allowed j β μ free m)
  have z := le.trans (sub_le_iff_le_add'.mp (endAt _ (le_max_left K n)))
  unfold terms at z ⊢
  exact z

/-- If a finite prefix of the rate exceeds the 2.1 test, reducing
source strength cannot make that sufficient test work. -/
theorem obstruction (hj : 2 ≤ lateral j) (K : ℕ)
    (big : 21*margin a j < 10*running (rate a e j β μ) K) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, 21*(-earlyTurn (along a e j s) j) <
      10*running (terms a e j β μ s) K := by
  have k := ((firstRate a e hj).const_mul 21).eventually_lt
    ((fixedLimit a e j β μ K).const_mul 10) big
  filter_upwards [k,self_mem_nhdsWithin] with s cmp pos
  rw [← mul_div_assoc,← mul_div_assoc] at cmp
  exact (div_lt_div_iff_of_pos_right (show 0 < s from pos)).mp cmp

end LightDeflection.Dynamic.Links.Collective
