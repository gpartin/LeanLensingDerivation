import LightDeflection.EmptyRead
import LightDeflection.Variation
import LightDeflection.BodyCone
noncomputable section
namespace LightDeflection.EmptyFar
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000

/-- Smooth exterior extension. The origin will be restored by locality. -/
def tailP (s : ℝ) (i : CubicSite) := -w (R s i ^ 2)

theorem rootSmooth (i : CubicSite) :
    HasDerivAt (fun s => Real.sqrt (tailP s i)) 0 0 := by
  let f (s : ℝ) := 3*s*(c19SliceKernel i*(38-s*c19SliceKernel i))^5 / 19^8
  have e (s : ℝ) : Real.sqrt (tailP s i) = s^2*Real.sqrt (f s) := by
    have q : tailP s i = (s^2)^2 * f s := by unfold tailP w R f; ring
    rw [q,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (sq_nonneg _)]
  have c : ContinuousAt (fun s => s * Real.sqrt (f s)) 0 := by unfold f; fun_prop
  have d : Tendsto (fun s => s * Real.sqrt (f s)) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    simpa using (c.tendsto.mono_left (nhdsWithin_le_nhds (s:= {(0:ℝ)}ᶜ)))
  rw [hasDerivAt_iff_tendsto_slope]
  apply d.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  change s ≠ 0 at hs
  rw [slope_def_field,e,e]
  field_simp
  ring

def waveSeed (a : Launch) (e s : ℝ) (n : ℕ) (p : CubicSite → ℝ) : Q :=
  ⟨(rotatingLayers (1/19) 0 (R s) p n).psi, fun i k =>
    (beam a e n).chi i k - ((s*c19SliceKernel i : ℝ):ℂ)*haloDirection k⟩

def probe (a : Launch) (e : ℝ) (p : ℝ → CubicSite → ℝ) (s : ℝ) :=
  evolve Wave.tick (waveSeed a e s 0 (p s)) (waveSeed a e s 1 (p s))

theorem seedRegular (a : Launch) (e : ℝ) (n : ℕ) :
    regular (fun s => waveSeed a e s n (tailP s)) := by
  constructor
  · intro i k
    simp only [waveSeed]
    fun_prop
  · intro i k
    have h : DifferentiableAt ℝ (fun s => V2.centeredPhaseRateSq (1/19)
        (R s i ^ 2 + tailP s i)) 0 := by unfold V2.centeredPhaseRateSq tailP w R; fun_prop
    have t := h.sqrt (by norm_num [R,tailP,w,V2.centeredPhaseRateSq])
    have root := (rootSmooth i).differentiableAt
    have u : DifferentiableAt ℝ (fun s => V2.harmonicPhaseStep (1/19)
        (R s i ^ 2 + tailP s i)) 0 := by
      simp only [V2.harmonicPhaseStep,Complex.mk_eq_add_mul_I]
      have v : DifferentiableAt ℝ (fun s => R s i ^ 2 + tailP s i) 0 := by
        unfold tailP w R; fun_prop
      fun_prop
    change DifferentiableAt ℝ (fun s => V2.clockAmplitude (tailP s i) (1/19)
      (R s i ^ 2 + tailP s i) n * haloDirection k) 0
    unfold V2.clockAmplitude
    fun_prop

end LightDeflection.EmptyFar
