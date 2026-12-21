import LightDeflection.ReserveFailure
import LightDeflection.FlightReturn
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Aperture
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- The positive part can have a kink where a link has zero initial work. -/
def Right (f : ℝ → ℝ) (d : ℝ) : Prop :=
  Tendsto (fun s => (f s - f 0)/s) (𝓝[>] 0) (𝓝 d)

def gate (x d : ℝ) := if 0 < x then d else if x < 0 then 0 else max d 0

variable {f g : ℝ → ℝ} {d e : ℝ}

theorem fromSmooth (h : DifferentiableAt ℝ f 0) : Right f (deriv f 0) := by
  simpa only [Right,smul_eq_mul,div_eq_inv_mul] using slopeRight h.hasDerivAt

theorem gateRight (h : DifferentiableAt ℝ f 0) :
    Right (fun s => plus (f s)) (gate (f 0) (deriv f 0)) := by
  have v := fromSmooth h
  unfold Right at *
  unfold gate
  split_ifs with a b
  · apply v.congr'
    filter_upwards [(h.continuousAt.tendsto.eventually_const_lt a).filter_mono
      (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))] with s hs
    simp only [plus,max_eq_left a.le,max_eq_left hs.le]
  · apply tendsto_const_nhds.congr'
    filter_upwards [(h.continuousAt.tendsto.eventually_lt_const b).filter_mono
      (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))] with s hs
    simp only [plus,max_eq_right b.le,max_eq_right hs.le,sub_self,zero_div]
  · have z : f 0 = 0 := le_antisymm (le_of_not_gt a) (le_of_not_gt b)
    apply (v.max (tendsto_const_nhds (x:=(0:ℝ)))).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have p : 0 < s := hs
    simp only [z,plus,max_self,sub_zero,div_eq_mul_inv,
      max_mul_of_nonneg _ _ (inv_nonneg.mpr p.le),zero_mul]

theorem rightSub (h : Right f d) (k : Right g e) :
    Right (fun s => f s - g s) (d-e) := by
  unfold Right at *
  apply (h.sub k).congr
  intro s
  ring

theorem rightScale (c : ℝ) (h : Right f d) : Right (fun s => c*f s) (c*d) := by
  unfold Right at *
  apply (h.const_mul c).congr
  intro s
  ring

theorem rightSum {ι : Type} (D : Finset ι) {p : ℝ → ι → ℝ} {v : ι → ℝ}
    (h : ∀ i ∈ D, Right (fun s => p s i) (v i)) :
    Right (fun s => ∑ i ∈ D, p s i) (∑ i ∈ D, v i) := by
  unfold Right at *
  simp only [← Finset.sum_sub_distrib,Finset.sum_div]
  exact tendsto_finsetSum _ h

theorem streamSmooth {q : ℝ → History} (h : ∀ n, regular (fun s => q s n))
    (n : ℕ) (i : CubicSite) (k : C19Neighbor) :
    DifferentiableAt ℝ (fun s => stream (q s) n i k) 0 := by
  unfold stream
  apply DifferentiableAt.fun_sum
  intro c _
  exact (((feedSmooth h n c i (nb i k)).sub (feedSmooth h n c (nb i k) i)).const_mul
    (c19Weight k)).div_const 2

end LightDeflection.Dynamic.Flyby.Aperture
