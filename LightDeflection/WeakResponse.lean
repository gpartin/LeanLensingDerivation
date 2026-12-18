import LightDeflection.ForceTangent
import LightDeflection.NativeOnset
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology


variable (j : CubicSite) (n : ℕ)

/-- Differentiate the positive energy in the native carrier quadratures. -/
def responseAt (i : CubicSite) :=
  let x := launchField j 0
  let v := twiceSummed (nativeSensitivity j)
  337/2 * (2*dotR (x (n+1) i - x n i) (v (n+1) i - v n i)) +
    ∑ d : C19Neighbor, c19Weight d *
      ((2*dotR (x n (nb i d) - x (n+1) i) (v n (nb i d) - v (n+1) i) +
        2*dotR (x (n+1) (nb i d) - x n i) (v (n+1) (nb i d) - v n i))/4)

attribute [local irreducible] twiceSummed

theorem responseLaw (i : CubicSite) :
    HasDerivAt (fun s => Carrier.energy (lit (setup j) s) n i) (responseAt j n i) 0 := by
  let h := fieldTangent j
  have k := (squaredResponse ((h (n+1) i).fun_sub (h n i))).const_mul (337/2:ℝ)
  have b (d : C19Neighbor) (_ : d ∈ (Finset.univ : Finset C19Neighbor)) :=
    (((squaredResponse ((h n (nb i d)).fun_sub (h (n+1) i))).add
       (squaredResponse ((h (n+1) (nb i d)).fun_sub (h n i)))).div_const 4).const_mul (c19Weight d)
  exact k.add (HasDerivAt.fun_sum b)

def signedResponse (t : ℤ) :=
  ∑ i ∈ downstream (cloud j n) t, inwardAxis j i * responseAt j n i

theorem responseFull (t : ℤ) :
    HasDerivAt (fun s => frontMoment j s t (inwardAxis j) n) (signedResponse j n t) 0 := by
  unfold frontMoment signedResponse
  exact HasDerivAt.fun_sum fun i _ => (responseLaw j n i).const_mul _

theorem responseCombined (cut : ℕ → ℤ) :
    HasDerivAt (fun s => excess j s cut 0 n) (signedResponse j n (cut n)) 0 := by
  simp only [exactExcess,zero_mul,sub_zero,beamMoment]
  exact responseFull j n _

theorem signedBehind (cut fast : ℕ → ℤ) (h : cut n ≤ fast n) :
    HasDerivAt (fun s => excess j s cut 0 n - excess j s fast 0 n)
      (∑ i ∈ (cloud j n).filter (fun i => cut n ≤ depth i ∧ depth i < fast n),
         inwardAxis j i * responseAt j n i) 0 := by
  have eq : signedResponse j n (cut n) - signedResponse j n (fast n) =
      ∑ i ∈ (cloud j n).filter (fun i => cut n ≤ depth i ∧ depth i < fast n),
        inwardAxis j i * responseAt j n i := by
    simp only [signedResponse,downstream,Finset.sum_filter,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases a : fast n ≤ depth i
    · simp [a,h.trans a,not_lt.mpr a]
    · simp [a,lt_of_not_ge a]
  rw [← eq]
  exact (responseCombined j n cut).sub (responseCombined j n fast)

end LightDeflection.Dynamic.Flyby.Modes
