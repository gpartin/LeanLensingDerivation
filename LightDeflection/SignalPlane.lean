import LightDeflection.SignalRate

noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Complex transverse perturbation only. Its equations are the tangent
step on the ambient rotating history, not the nonlinear packet equations. -/
def plane (e : ℝ) (z U V : ℂ) : History := fun n =>
  ⟨fun i => ![(beta*z)^n*(V*profile e i),0,0],
   fun i => ![(alpha*z)^n*(U*profile e i),0,0]⟩

def tangentAt (q : History) (n : ℕ) (i : CubicSite) :=
  let out := LeanMetric.step dt grid (fun _ => alpha^(n+1)*radius0)
    (fun _ => beta^(n+1)*pop0) (fun j => (q n).chi j 0) (fun j => (q n).psi j 0)
    (fun j => (q (n+1)).chi j 0) (fun j => (q (n+1)).psi j 0)
  out.chi i 0 = (q (n+2)).chi i 0 ∧ out.psi i 0 = (q (n+2)).psi i 0

private theorem oldPower (a z U f : ℂ) (n : ℕ) (u : unit z) :
    (a*z)^n*(U*f) = a^n*(star z*(z^(n+1)*U)*f) := by
  unfold unit at u
  rw [mul_pow,pow_succ]
  linear_combination -(a^n*z^n*U*f)*u

private theorem midPower (a z U f : ℂ) (n : ℕ) :
    (a*z)^(n+1)*(U*f) = a^(n+1)*(z^(n+1)*U*f) := by rw [mul_pow]; ring

private theorem endPower (a z U f : ℂ) (n : ℕ) :
    (a*z)^(n+2)*(U*f) = a^(n+2)*(z*(z^(n+1)*U)*f) := by rw [mul_pow,pow_succ z]; ring

theorem planeExists {e x : ℝ} (lo : 0 < symbol e) (hi : symbol e ≤ 96)
    (h : seen (symbol e) x) :
    ∃ U V : ℂ, U ≠ 0 ∧ V ≠ 0 ∧ ∀ n i, tangentAt (plane e (circle x) U V) n i := by
  obtain ⟨ua,ub,_,_,_,_,a,b⟩ := reference_rotors
  have c := (bounds lo hi).2.2.2.1
  obtain ⟨U,V,p,q,g,k⟩ := LeanMetric.amplitudes _ _ _ _ _ _ _ a b c.ne' h.1
  refine ⟨U,V,p,q,?_⟩
  intro n i
  unfold tangentAt
  simp only [plane,Matrix.cons_val_zero]
  simp_rw [endPower _ _ _ _ n,midPower _ _ _ _ n,oldPower _ _ _ _ n (unit_circle x)]
  apply wave_step grid _ _ (spatial e) _ _ _ _ _ _ _ _ n i ua ub
  · linear_combination (circle x)^(n+1)*g
  · linear_combination (circle x)^(n+1)*k

def phaseRatio (e : ℝ) (d : C19Neighbor) := circle ((rise d:ℝ)*e)

theorem profileRatio (e : ℝ) (i : CubicSite) (d : C19Neighbor) :
    profile e (nb i d) = phaseRatio e d * profile e i := by
  have f (l : CubicSite) :
      profile e l = circle ((depth l:ℝ)*e) := by
    have a : LeanDirac.latticePhase (Wave.scale e ray) l = (depth l:ℝ)*e := by
      simp [LeanDirac.latticePhase,Wave.scale,ray,LightDeflection.Dynamic.direction,
        Fin.sum_univ_three,depth]
      ring
    rw [profile,a]
    simp [Wave.carrier,mode,exampleLaunch,Wave.profile,Wave.tangent,circle]
  have mul (x y : ℝ) : circle x * circle y = circle (x+y) := by
    apply Complex.ext <;> simp [circle,Real.cos_add,Real.sin_add]
    ring
  rw [f,f,phaseRatio,mul,stepDepth,rise]
  congr 1
  push_cast
  ring

theorem planeAt (e : ℝ) (z U V : ℂ) (u : Complex.normSq (alpha*z) = 1)
    (n : ℕ) (i : CubicSite) :
    HarmonicAt (plane e z U V) n i (alpha*z) (phaseRatio e) := by
  have a : star (alpha*z)*(alpha*z) = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, u,Complex.ofReal_one]
  constructor <;> intros <;> simp only [Carrier.amp,plane,Matrix.cons_val_zero,profileRatio,pow_succ]
  · linear_combination -((alpha*z)^n*(U*profile e i))*a
  · ring
  · linear_combination -((alpha*z)^n*(U*(phaseRatio e _ * profile e i)))*a
  · ring
  · ring

theorem diagonalBand {e : ℝ} (he : 0 < e) (hp : e < Real.pi) :
    0 < symbol e ∧ symbol e ≤ 96 := by
  rw [diagonal]
  have u := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hp.le he
  rw [Real.cos_zero] at u
  constructor
  · linarith [Real.cos_le_one (2*e)]
  · linarith [Real.neg_one_le_cos e,Real.neg_one_le_cos (2*e)]

theorem allPlanes {e : ℝ} (he : 0 < e) (hp : e < Real.pi)
    {z : ℂ} (hz : z ∈ (characteristic (symbol e)).roots.toFinset) :
    ∃ U V : ℂ, U ≠ 0 ∧ V ≠ 0 ∧ ∀ n i, tangentAt (plane e z U V) n i := by
  obtain ⟨lo,hi⟩ := diagonalBand he hp
  obtain ⟨a,b,c,d,_,_,_,_,_,_,ha,hb,hc,hd,eq⟩ := complete lo hi
  rw [eq] at hz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact planeExists lo hi ha
  · exact planeExists lo hi hb
  · exact planeExists lo hi hc
  · exact planeExists lo hi hd

theorem planeRate (e : ℕ → ℝ) (z U V : ℕ → ℂ) (w : C19Neighbor → ℝ)
    (n : ℕ → ℕ) (i : ℕ → CubicSite) (mesh : Tendsto e atTop (𝓝 0))
    (h : ∀ᶠ j in atTop, 0 < e j ∧
      z j ∈ (characteristic (symbol (e j))).roots.toFinset) :
    Tendsto (fun j => transportRate (plane (e j) (z j) (U j) (V j)) (n j) (i j) w)
      atTop (𝓝 0) := by
  refine fineRate _ _ _ _ (fun j => symbol (e j)) z (fun j => phaseRatio (e j)) ?_ ?_
  · filter_upwards [h,mesh.eventually (gt_mem_nhds Real.pi_pos)] with j t u
    obtain ⟨lo,hi⟩ := diagonalBand t.1 u
    exact ⟨lo,hi,t.2,planeAt _ _ _ _ (labGap lo hi t.2).1 _ _⟩
  · intro d
    simpa [phaseRatio,circle, Function.comp_def] using
      (Real.continuous_sin.tendsto _).comp (mesh.const_mul (rise d:ℝ))

/-- Exclude a spurious zero from a vanishing denominator. -/
theorem planeEnergy {e : ℝ} {z U : ℂ} (V : ℂ) (he : 0 < e) (hp : e < Real.pi)
    (hz : z ∈ (characteristic (symbol e)).roots.toFinset)
    (hu : U ≠ 0) (n : ℕ) (i : CubicSite) :
    0 < Carrier.energy (plane e z U V) n i := by
  obtain ⟨lo,hi⟩ := diagonalBand he hp
  have u := (labGap lo hi hz).1
  have f : profile e i = circle (LeanDirac.latticePhase (Wave.scale e ray) i) := by
    simp [profile,Wave.carrier,mode,exampleLaunch,Wave.profile,Wave.tangent,circle]
  apply lt_of_lt_of_le _ (timeFloor lo hi hz (planeAt e z U V u n i))
  simp only [Carrier.amp,plane,Matrix.cons_val_zero,map_mul,map_pow,u,f,
    norm_unit (unit_circle _),one_pow,one_mul,mul_one]
  exact mul_pos (by norm_num) (Complex.normSq_pos.mpr hu)

/-- A convergent finite conversion of site/tick units cannot make the
single-mode projected chi energy rate a positive far-field standard. -/
theorem noPositiveRate (e : ℕ → ℝ) (z U V : ℕ → ℂ) (w : C19Neighbor → ℝ)
    (n : ℕ → ℕ) (i : ℕ → CubicSite) (mesh : Tendsto e atTop (𝓝 0))
    (h : ∀ᶠ j in atTop, 0 < e j ∧
      z j ∈ (characteristic (symbol (e j))).roots.toFinset)
    (conversion : ℕ → ℝ) {scale c : ℝ} (units : Tendsto conversion atTop (𝓝 scale))
    (pos : 0 < c) :
    ¬ Tendsto (fun j => |conversion j *
      transportRate (plane (e j) (z j) (U j) (V j)) (n j) (i j) w|) atTop (𝓝 c) := by
  intro claimed
  have t := tendsto_nhds_unique claimed (units.mul (planeRate e z U V w n i mesh h)).abs
  rw [mul_zero,abs_zero] at t
  exact pos.ne' t

end LightDeflection.Dynamic.Flyby.Modes
