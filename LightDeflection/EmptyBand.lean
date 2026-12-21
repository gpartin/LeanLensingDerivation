import LightDeflection.EmptyProfile
noncomputable section
namespace LightDeflection.EmptyFar
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000

def Valid (s : ℝ) := ∀ i, 0 < R s i ∧ 0 ≤ P s i ∧
  0 ≤ V2.centeredPhaseRateSq (1/19) (R s i ^ 2 + P s i)

theorem smallProfile : ∀ᶠ s in 𝓝[≥] (0:ℝ), Valid s := by
  obtain ⟨M,hm,g⟩ := c19_slice_kernel_inverse_distance_bound
  have mp : 0 < M+1 := by linarith
  filter_upwards [self_mem_nhdsWithin,
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1) : ∀ᶠ s in 𝓝 (0:ℝ), s < 1).filter_mono nhdsWithin_le_nhds,
    (gt_mem_nhds (by positivity : (0:ℝ) < 1/(M+1)) : ∀ᶠ s in 𝓝 (0:ℝ), s < 1/(M+1)).filter_mono nhdsWithin_le_nhds]
    with s hs u v
  change 0 ≤ s at hs
  intro i
  have a := (le_abs_self _).trans ((g i).trans
    (div_le_self hm (by linarith [lattice_radius_nonnegative i])))
  have b : s*c19SliceKernel i < 1 := (mul_le_mul_of_nonneg_left (a.trans (by linarith : M ≤ M+1)) hs).trans_lt ((lt_div_iff₀ mp).mp v)
  have r : 18 < R s i := by unfold R; linarith
  have t : R s i ≤ 19 := sub_le_self _ (mul_nonneg hs (kernelPositive i).le)
  have q : 0 ≤ 361 - (R s i)^2 := by nlinarith
  have j : 361 - (R s i)^2 ≤ 37 := by nlinarith
  have w₀ : -w (R s i ^ 2) = 3*(361-R s i^2)^5/19^8 := by rw [w]; ring
  have so : 0 ≤ source i ∧ source i ≤ 1 := by unfold source; split <;> norm_num
  have l : 0 < R s i := by linarith
  have d : 0 ≤ P s i := by rw [P,w₀]; have := so.1; positivity
  have f : 12*s*source i / R s i ≤ 1 := by
    apply (div_le_iff₀ l).mpr
    nlinarith [mul_le_mul_of_nonneg_left so.2 hs]
  have e : P s i ≤ 2 := by
    rw [P,w₀]
    linarith only [f,pow_le_pow_left₀ q j 5]
  refine ⟨l,d,?_⟩
  unfold V2.centeredPhaseRateSq
  exact mul_nonneg (by positivity) (by linarith only [e,q])

theorem exactMotion (s : ℝ) (h : Valid s) :
    Stage1.FreelyEvolves (1/19) (field s) := by
  intro n
  have same : FlatClock.incident 19 = Stage1.incidentPotential infiniteGeometry :=
    funext fun q => funext fun i => funext fun p => funext fun c => Stage1.incident_is_native q i p c
  rw [← same]
  apply (FlatClock.flat_rotating_step_iff 19 (1/19) 0 (by norm_num) (R s) (P s)
    (fun i => (h i).2.1) (by norm_num [V2.centeredPhaseRateSq]) (fun i => (h i).2.2) n).2
  intro i
  exact (rowLaw s i (h i).1 (P s i)).mpr rfl

end LightDeflection.EmptyFar
