import LightDeflection.CrossCost
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

def baseAt (r : History) (D : Patch) (v : C19Neighbor → ℝ) (n : ℕ) :=
  project (bondCost (referenceFeed r n)) D (fun d => |v d|)

theorem scaledResponse (q r : History) (D : Patch) (v : C19Neighbor → ℝ) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) :
    t * |responseAt q r D v n| ≤ errorAt q r D v n + t^2 * baseAt r D v n := by
  have k := projectionBound D v (J:=fun i d => t * responseLink q r n i d)
    (K:=fun i d => bondCost (feedPair bothCost q r n) i d +
      t^2 * bondCost (referenceFeed r n) i d)
    (fun i d => by rw [abs_mul,abs_of_nonneg ht]; exact scaledLink q r n i d t ht)
  have mul (v t x : ℝ) : v * (t * x) = t * (v * x) := mul_left_comm _ _ _
  unfold project at k
  simp only [mul_add,mul (t:=t),mul (t:=t^2),Finset.sum_add_distrib,
      ← Finset.mul_sum,abs_mul,abs_of_nonneg ht] at k
  exact k

def referenceSeries (r : History) (j : CubicSite) (n : ℕ) :=
  baseAt r (screen j) sideways (n+2)
def responseSeries (q r : History) (j : CubicSite) (n : ℕ) :=
  responseAt q r (screen j) sideways (n+2)

theorem referenceNonneg (r : History) (j : CubicSite) (n : ℕ) :
    0 ≤ referenceSeries r j n := by
  have h := scaledResponse r r (screen j) sideways (n+2) 1 zero_le_one
  have z : errorAt r r (screen j) sideways (n+2) = 0 := by
    simp [errorAt,project,bondCost,feedPair,bothCost,pairCost]
  rw [z,zero_add,one_pow,one_mul,one_mul] at h
  exact (abs_nonneg _).trans h

theorem responseSummable {q r : History} {j : CubicSite}
    (k : Summable (errors q r j)) (b : Summable (referenceSeries r j)) :
    Summable (responseSeries q r j) := by
  apply (k.add b).of_norm_bounded
  intro n
  have h := scaledResponse q r (screen j) sideways (n+2) 1 zero_le_one
  rw [one_pow,one_mul,one_mul] at h
  exact h

theorem sumScaled {q r : History} {j : CubicSite}
    (k : Summable (errors q r j)) (b : Summable (referenceSeries r j))
    (t : ℝ) (ht : 0 ≤ t) :
    t * |∑' n, responseSeries q r j n| ≤
      (∑' n, errors q r j n) + t^2 * ∑' n, referenceSeries r j n := by
  have u := (responseSummable k b).norm
  rw [← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm u) ht).trans ?_
  rw [← tsum_mul_left,← tsum_mul_left,← Summable.tsum_add k (b.mul_left _)]
  exact (u.mul_left t).tsum_le_tsum (fun n =>
    scaledResponse q r (screen j) sideways (n+2) t ht) (k.add (b.mul_left _))

end LightDeflection.Dynamic
