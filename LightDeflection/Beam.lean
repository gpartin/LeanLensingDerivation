import LightDeflection.Edge
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

open Stage2

def direction : Wave.V := ![0,1,1]

structure Launch where
  amp : ℝ
  bias : ℝ
  radius : bias^2+amp^2=361
  lit : amp ≠ 0
  offset : bias ≠ 0

def exampleLaunch : Launch :=
  ⟨1,Real.sqrt 360,by rw [Real.sq_sqrt (by norm_num)]; norm_num,one_ne_zero,by positivity⟩

def mode (a : Launch) : Wave.Mode direction where
  u := ![a.amp,0,0]
  v := 0
  bias := ![0,0,a.bias]
  transverseU := by simp [Wave.inner3,direction]
  transverseV := by simp [Wave.inner3]
  orthU := by simp [Wave.inner3]
  orthV := by simp [Wave.inner3]
  radius := by simpa [Wave.inner3,sq] using a.radius

def beam (a : Launch) (e : ℝ) := Wave.history (mode a) e

theorem launchData (a : Launch) (e : ℝ) (i : CubicSite) :
    Complex.normSq ((beam a e 1).chi i 0) = a.amp^2 ∧
    (beam a e 1).chi i 2 = (a.bias:ℂ) ∧ W (beam a e 1) i 1 = 0 := by
  have aux (θ : ℝ) : Complex.normSq (Wave.carrier (mode a) θ 0) = a.amp^2 := by
    simp [Complex.normSq_apply,Wave.carrier,Wave.profile,Wave.tangent,mode]
    linear_combination a.amp^2 * Real.sin_sq_add_cos_sq θ
  refine ⟨aux _,?_,?_⟩
  · apply Complex.ext <;> simp [beam,Wave.history,Wave.carrier,Wave.profile,Wave.tangent,mode]
  · simp [W,wedge,beam,Wave.history,c3Zero]

structure Bath (b : ℕ → Q) : Prop where
  free : Stage1.FreelyEvolves Wave.tick b
  axis : ∀ n i, axial (b n) i
  radius : ∀ n i, 14 < ‖(b n).chi i 2‖ ∧ ‖(b n).chi i 2‖ < 16
  bound : ∀ n i, ‖(b n).psi i 2‖ < 38
  present : ∀ n i, (b n).psi i 2 ≠ 0

def pop (s : ℝ) (i : CubicSite) := population s (c19SliceKernel i) (FlatClock.L c19SliceKernel i)
def rad (s : ℝ) (i : CubicSite) := radius s (c19SliceKernel i)

theorem environment : ∀ᶠ s : ℝ in 𝓝 0, Bath (history s) ∧ ∀ n i,
    ‖(history s n).chi i 2‖ = rad s i ∧ ‖(history s n).psi i 2‖^2 = pop s i := by
  obtain ⟨M,hm,bound⟩ := c19_slice_kernel_inverse_distance_bound
  have h : 0 < M+1 := by linarith
  have hu (i : CubicSite) : |c19SliceKernel i| ≤ M+1 :=
    ((bound i).trans (div_le_self hm (by linarith [lattice_radius_nonnegative i]))).trans (by linarith)
  have hl (i : CubicSite) : |FlatClock.L c19SliceKernel i| ≤ M+1 := by
    rw [show FlatClock.L c19SliceKernel i = _ from c19_slice_kernel_fundamental i]
    split <;> simp <;> linarith
  filter_upwards [point_histories,admissible h hu hl,
    Metric.ball_mem_nhds (0:ℝ) (show 0 < (1/2)/(M+1) by positivity)] with s hs ok small
  have eq (n : ℕ) (i : CubicSite) :
      ‖(history s n).chi i 2‖ = rad s i ∧ ‖(history s n).psi i 2‖^2 = pop s i := by
    have hc := infinite_clock_density 1 (1/19) K n (by norm_num) background_interior.2.2.1.le
    simp only [one_div] at hc
    have hp := infinite_clock_density _ _ _ n (ok i).2.1.le (ok i).2.2.le
    constructor
    · rw [← Real.sqrt_sq (norm_nonneg _),← Complex.normSq_eq_norm_sq]
      simp [history,bodyHistory,V37WeakSourceBalance.rotatingLayers,c3ScaleComplex,
        c3ScaleReal,haloDirection,basis,Complex.normSq_mul,Complex.normSq_ofReal,hc,
        ← sq,Real.sqrt_sq (ok i).1.le,rad]
    · rw [← Complex.normSq_eq_norm_sq]
      simpa [history,bodyHistory,V37WeakSourceBalance.rotatingLayers,c3ScaleComplex,
        haloDirection,basis,pop] using hp
  refine ⟨⟨hs.1,gravityAxial s,?_,?_,?_⟩,eq⟩
  · intro n i
    rw [(eq n i).1]
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,lt_div_iff₀ h] at small
    have m : |s*c19SliceKernel i| < 1/2 := by
      rw [abs_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hu i) (abs_nonneg _)) small
    unfold rad radius
    constructor <;> linarith [(abs_lt.mp m).1,(abs_lt.mp m).2]
  · intro n i
    have hb := (ok i).2.2
    unfold V2.centeredPhaseRateSq at hb
    have hp := (ok i).2.1
    have part := pos_of_mul_pos_right hb (by positivity)
    have ea := (eq n i).2
    unfold pop at ea
    nlinarith [sq_nonneg (radius s (c19SliceKernel i))]
  · intro n i he
    have z := (eq n i).2
    rw [he,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at z
    exact (ok i).2.1.ne z

theorem gainNorm : ‖gain‖ = 2/361 := by
  change ‖2*((((1/19:ℝ):ℂ))^2)‖ = _
  norm_num [norm_mul,norm_pow]

theorem gainNe : gain ≠ 0 := norm_pos_iff.mp (by rw [gainNorm]; norm_num)

end LightDeflection.Dynamic
