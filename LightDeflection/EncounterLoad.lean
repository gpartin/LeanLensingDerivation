import LightDeflection.EmptyWindow
import LightDeflection.MovingBearing
import LightDeflection.FiniteHeading
noncomputable section
namespace LightDeflection.EmptyFar
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000

/-- P/s extended without dividing by s. Only the origin survives at s=0. -/
def residual (s : ℝ) (i : CubicSite) :=
  3*(c19SliceKernel i*(38-s*c19SliceKernel i))^5 / 19^8

def loadPerUnit (s : ℝ) (i : CubicSite) :=
  (s^2)^2 * residual s i + 12 * source i / R s i

theorem factorLoad (s : ℝ) (i : CubicSite) : P s i = s * loadPerUnit s i := by
  rw [P,loadPerUnit,residual,w,R]
  ring

theorem centralLoad (i : CubicSite) :
    loadPerUnit 0 i = if i = 0 then 12/19 else 0 := by
  rw [loadPerUnit,source,R]
  split <;> norm_num

theorem rootRegular (i : CubicSite) :
    DifferentiableAt ℝ (fun s => Real.sqrt (loadPerUnit s i)) 0 := by
  by_cases h : i = 0
  · have e : DifferentiableAt ℝ (fun s => loadPerUnit s i) 0 := by
      unfold loadPerUnit residual R
      fun_prop (disch := norm_num)
    exact e.sqrt (by rw [centralLoad,ite_eq_left h]; norm_num)
  · have e (s : ℝ) : Real.sqrt (loadPerUnit s i) = s^2 * Real.sqrt (residual s i) := by
      simp only [loadPerUnit,source,ite_eq_right h,mul_zero,zero_div,add_zero,
        Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (sq_nonneg _)]
    have d : DifferentiableAt ℝ (fun s => residual s i) 0 := by unfold residual; fun_prop
    have v : 0 < residual 0 i := by
      have := kernelPositive i
      simp only [residual,zero_mul,sub_zero]
      positivity
    simp_rw [e]
    exact ((differentiableAt_id (𝕜:=ℝ)).pow 2).mul (d.sqrt v.ne')

def seedPsi (s : ℝ) (n : ℕ) (i : CubicSite) :=
  c3ScaleComplex (V2.clockAmplitude (loadPerUnit s i) (1/19)
    (R s i ^ 2 + P s i) n) haloDirection

theorem psiRegular (n : ℕ) (i : CubicSite) (k : Fin 3) :
    DifferentiableAt ℝ (fun s => seedPsi s n i k) 0 := by
  have r := rootRegular i
  have d : DifferentiableAt ℝ (fun s => R s i ^ 2 + P s i) 0 := by
    unfold P R w
    fun_prop (disch := norm_num)
  have h : DifferentiableAt ℝ (fun s => V2.centeredPhaseRateSq (1/19)
      (R s i ^ 2 + P s i)) 0 := by unfold V2.centeredPhaseRateSq; fun_prop
  have t := h.sqrt (by norm_num [R,P,w,V2.centeredPhaseRateSq])
  simp only [seedPsi,c3ScaleComplex,V2.clockAmplitude,V2.harmonicPhaseStep,Complex.mk_eq_add_mul_I]
  fun_prop

theorem restoreSeed (s : ℝ) (hs : 0 ≤ s) (n : ℕ) (i : CubicSite) :
    c3ScaleReal (Real.sqrt s) (seedPsi s n i) = (field s n).psi i := by
  have h : Real.sqrt (P s i) = Real.sqrt s * Real.sqrt (loadPerUnit s i) :=
    by rw [factorLoad,Real.sqrt_mul hs]
  funext k
  simp only [field,rotatingLayers,seedPsi,c3ScaleReal,c3ScaleComplex,V2.clockAmplitude,h]
  push_cast
  ring

end LightDeflection.EmptyFar
