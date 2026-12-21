import LightDeflection.Point
import LightDeflection.Inner
import LeanMetric.Optical

noncomputable section
namespace LightDeflection.Standard
open Filter Topology LeanEinstein LeanEinstein.Stage2 LeanMetric
open scoped LeanEinstein.Stage2

/-- Squared length from a local round trip at a *specified* normalized
signal speed. No assumption that a pulse realizes that speed. -/
def rulerSq (d : ℝ) := (1-d)^2 * indexSq d

theorem localRadar (d v l : ℝ) (hv : 0 < v) (hl : 0 < l)
    (signal : v^2 * indexSq d = 1) :
    rangeRatio ((1-d)*(2*l/v)/2) l = rulerSq d := by
  rw [Optical.radar hv hl,rulerSq,div_eq_iff (sq_pos_of_pos hv).ne']
  linear_combination -((1-d)^2)*signal

theorem localScales :
    rulerSq 0 = 1 ∧ HasDerivAt rulerSq (2*(eta-1)) 0 ∧
    HasDerivAt (fun d => (indexSq d)⁻¹) (-2*eta) 0 := by
  have t := (((hasDerivAt_id' (0:ℝ)).const_sub 1).pow 2).mul response
  have v := response.inv (by simp [base])
  simp only [Pi.pow_apply,sub_zero,one_pow,base,mul_one,one_mul] at t v
  refine ⟨by simp [rulerSq,base],?_,?_⟩
  · convert t using 1
    · rfl
    · ring
  · convert v using 1
    ring


theorem zeroDent (n : ℕ) (i : Site) : relativeDent 0 n i = 0 := by
  have e := (point_histories.self_of_nhds.2 n).2.1 i
  unfold relativeDent bodyDent
  rw [show V37CycleClockLoad.clock (bodyHistory c19SliceKernel 0 n) i = _ from e]
  norm_num [radius]

theorem pointStandard (n : ℕ) {i : Site} (hi : i ≠ 0) :
    ∀ᶠ s : ℝ in 𝓝 0,
      Stage1.FreelyEvolves (1/19) (history s) ∧
      1-relativeDent s n i =
        V37CycleClockLoad.clock (history s n) i / (χref/19) ∧
      rulerSq (relativeDent s n i) = (1-relativeDent s n i)^2 * localIndex s i := by
  filter_upwards [sameHistory n hi] with s e
  refine ⟨e.1,?_,by rw [e.2,rulerSq]⟩
  unfold relativeDent bodyDent history
  exact sub_sub_cancel _ _

theorem scaledDent (n : ℕ) (i : Site) (a : ℝ) :
    DifferentiableAt ℝ (fun s => relativeDent (s/a) n i) 0 := by
  have da := (hasDerivAt_id' (0:ℝ)).div_const a
  have dc' : HasDerivAt (fun t => relativeDent t n i) (c19SliceKernel i/χref)
      ((0:ℝ)/a) := by rw [zero_div]; exact (measured_point_response n).2.1 i
  exact (dc'.comp 0 da).differentiableAt

theorem transfer (d : ℕ → ℝ → ℝ) (z : ∀ j, d j 0 = 0)
    (m : ∀ j, DifferentiableAt ℝ (d j) 0) (D : ℝ)
    (lim : Tendsto (fun j => deriv (d j) 0) atTop (𝓝 D))
    (f : ℝ → ℝ) (b : ℝ) (p : HasDerivAt f b 0) :
    Tendsto (fun j => deriv (fun s => f (d j s)) 0) atTop (𝓝 (b*D)) := by
  apply (lim.const_mul b).congr
  intro j
  have u : HasDerivAt f b (d j 0) := by rw [z]; exact p
  exact (u.comp 0 (m j).hasDerivAt).deriv.symm

theorem channels (d : ℕ → ℝ → ℝ) (z : ∀ j, d j 0 = 0)
    (m : ∀ j, DifferentiableAt ℝ (d j) 0) (D : ℝ)
    (lim : Tendsto (fun j => deriv (d j) 0) atTop (𝓝 D)) :
    Tendsto (fun j => deriv (fun s => 1-d j s) 0) atTop (𝓝 (-D)) ∧
    Tendsto (fun j => deriv (fun s => rulerSq (d j s)) 0) atTop (𝓝 (2*(eta-1)*D)) ∧
    Tendsto (fun j => deriv (fun s => (indexSq (d j s))⁻¹) 0) atTop (𝓝 (-2*eta*D)) := by
  refine ⟨?_,transfer d z m D lim rulerSq (2*(eta-1)) localScales.2.1,transfer d z m D lim (fun x => (indexSq x)⁻¹) (-2*eta) localScales.2.2⟩
  simpa using transfer d z m D lim (fun t => 1-t) (-1)
    (by simpa using (hasDerivAt_id' (0:ℝ)).const_sub 1)

theorem pointScales (n : ℕ) (a : ℕ → ℝ) (i : ℕ → Site)
    (ha : ∀ j, 0 < a j) (mesh : Tendsto a atTop (𝓝 0))
    {d : ℝ} (hd : 0 < d)
    (sep : Tendsto (fun j => a j*latticeRadius (i j)) atTop (𝓝 d)) :
    Tendsto (fun j => deriv (fun s => 1-relativeDent (s/a j) n (i j)) 0)
      atTop (𝓝 (-(mu/d))) ∧
    Tendsto (fun j => deriv (fun s => rulerSq (relativeDent (s/a j) n (i j))) 0)
      atTop (𝓝 (2*(eta-1)*(mu/d))) ∧
    Tendsto (fun j => deriv (fun s => (indexSq (relativeDent (s/a j) n (i j)))⁻¹) 0)
      atTop (𝓝 (-2*eta*(mu/d))) := by
  exact channels (fun j s => relativeDent (s/a j) n (i j))
    (fun j => by rw [zero_div]; exact zeroDent n _) (fun j => scaledDent n _ _)
    (mu/d) (continuum_point n a i ha mesh hd sep)

end LightDeflection.Standard
