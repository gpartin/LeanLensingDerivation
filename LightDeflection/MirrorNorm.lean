import LightDeflection.SiteForces
noncomputable section
namespace LightDeflection.Dynamic.Links.Collective
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

def squared (E : Patch) (L : Rows) :=
  ∑ c, ∑ i ∈ E, Complex.normSq (L c i)

def size (E : Patch) (L : Rows) := Real.sqrt (squared E L)

theorem positive (E : Patch) (L : Rows) : 0 ≤ squared E L :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

private theorem scaleSum {ι : Type} (S : Finset ι) (u v w : ι → ℝ)
    (t : ℝ) (ht : 0 ≤ t) (h : ∀ i, 2*t*|u i| ≤ v i + t^2*w i) :
    2*t*|∑ i ∈ S, u i| ≤ (∑ i ∈ S, v i) + t^2 * (∑ i ∈ S, w i) := by
  have p := mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs u S)
    (show 0 ≤ 2*t by positivity)
  rw [Finset.mul_sum] at p
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact p.trans (Finset.sum_le_sum fun i _ => h i)

theorem pooledCauchy (E : Patch) (L V : Rows) :
    |pairing E L V| ≤ size E L * size E V := by
  have h : ∀ t : ℝ, 0 ≤ t → t * |2*pairing E L V| ≤ squared E L + t^2*squared E V := by
    intro t ht
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),← mul_assoc,mul_comm t]
    unfold pairing squared
    apply scaleSum _ _ _ _ t ht
    intro c
    exact scaleSum _ _ _ _ t ht fun i => scaledDot _ _ t ht
  have k := optimizeScale (positive E V) h
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),Real.sqrt_mul (positive E L)] at k
  exact le_of_mul_le_mul_left k (by norm_num : (0:ℝ)<2)

def envelope (E : Patch) (L V R W : Rows) :=
  (size E (L-R) * size E (V+W) + size E (L+R) * size E (V-W))/4

private theorem polarize (l v r w : ℂ) :
    dotR (l-r) (v+w) + dotR (l+r) (v-w) = 2*(dotR l v - dotR r w) := by
  simp [dotR,Complex.mul_re]; ring

theorem reflectedBound (E : Patch) (L V R W : Rows)
    (h : pairing E R W = -pairing E L V) :
    |pairing E L V| ≤ envelope E L V R W := by
  have two : pairing E (L-R) (V+W) + pairing E (L+R) (V-W) =
      2*(pairing E L V - pairing E R W) := by
    simp only [pairing,Pi.sub_apply,Pi.add_apply,← Finset.sum_add_distrib,polarize,
      ← Finset.sum_sub_distrib,Finset.mul_sum]
  rw [h,show 2*(pairing E L V - -pairing E L V) = 4*pairing E L V by ring] at two
  have d := (abs_add_le (pairing E (L-R) (V+W)) (pairing E (L+R) (V-W))).trans
    (add_le_add (pooledCauchy _ _ _) (pooledCauchy _ _ _))
  rw [two,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)] at d
  unfold envelope
  exact (le_div_iff₀' (by norm_num : (0:ℝ)<4)).mpr d

end LightDeflection.Dynamic.Links.Collective
