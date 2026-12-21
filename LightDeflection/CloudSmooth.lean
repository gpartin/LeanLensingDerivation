import LightDeflection.BodyCore
import LightDeflection.BodyCalibration
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

/-- Transverse amplitude and external source strength. -/
abbrev Params := ℝ × ℝ

/- Upgrade the single-variable derivative propagation in Variation to
joint C¹ regularity at the origin. -/
theorem jointCast (a : ℝ) : ContDiffAt ℝ 1 (fun x : ℝ => (x:ℂ)) a :=
  Complex.ofRealCLM.contDiff.contDiffAt

theorem jointStar (a : ℂ) : ContDiffAt ℝ 1 (fun x => starRingEnd ℂ x) a :=
  Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt

theorem jointRe (a : ℂ) : ContDiffAt ℝ 1 (fun x : ℂ => x.re) a :=
  Complex.reCLM.contDiff.contDiffAt

theorem jointIm (a : ℂ) : ContDiffAt ℝ 1 (fun x : ℂ => x.im) a :=
  Complex.imCLM.contDiff.contDiffAt

attribute [local fun_prop] jointCast jointStar jointRe jointIm

def jointRows (x : Params → Q) :=
  (∀ i k, ContDiffAt ℝ 1 (fun s => (x s).chi i k) 0) ∧
  (∀ i k, ContDiffAt ℝ 1 (fun s => (x s).psi i k) 0)

theorem orbitLocal (n : ℕ) : (∀ i k, ContDiffAt ℝ 1 (fun s => (history s n).chi i k) 0) ∧
    (∀ i k, ContDiffAt ℝ 1 (fun s => (history s n).psi i k) 0) := by
  have hr (i) : ContDiffAt ℝ 1 (fun s => rad s i) 0 := by unfold rad radius; fun_prop
  have hp (i) : ContDiffAt ℝ 1 (fun s => pop s i) 0 := by
    unfold pop population radius w
    fun_prop (disch := norm_num)
  have pos (i) : 0 < pop 0 i := by simpa [pop,population,radius,K] using background_interior.1
  have band (i) : 0 < V2.centeredPhaseRateSq (1/19) (rad 0 i ^2+pop 0 i) := by
    simpa [rad,pop,population,radius,K] using background_interior.2.2.2
  have pitch (i) : ContDiffAt ℝ 1
      (fun s => Real.sqrt (V2.centeredPhaseRateSq (1/19) (rad s i ^2+pop s i))) 0 := by
    have dh : ContDiffAt ℝ 1
        (fun s => V2.centeredPhaseRateSq (1/19) (rad s i ^2+pop s i)) 0 := by
      unfold V2.centeredPhaseRateSq
      fun_prop
    exact dh.sqrt (band i).ne'
  constructor
  · intro i k
    change ContDiffAt ℝ 1 (fun s => V2.clockAmplitude 1 (1/19) K n *
      ((rad s i:ℂ)*haloDirection k)) 0
    fun_prop
  · intro i k
    change ContDiffAt ℝ 1 (fun s => V2.clockAmplitude (pop s i) (1/19)
      (rad s i ^ 2 + pop s i) n * haloDirection k) 0
    have root := (hp i).sqrt (pos i).ne'
    have unit : ContDiffAt ℝ 1
        (fun s => V2.harmonicPhaseStep (1/19) (rad s i ^2 + pop s i)) 0 := by
      simp only [V2.harmonicPhaseStep,Complex.mk_eq_add_mul_I]
      fun_prop
    unfold V2.clockAmplitude
    fun_prop

theorem areaJoint {x : Params → Q} (h : jointRows x) (i : CubicSite) (k : Fin 3) :
    ContDiffAt ℝ 1 (fun s => W (x s) i k) 0 := by
  obtain ⟨a,b⟩ := h
  fin_cases k <;> simp [W,wedge] <;> fun_prop

theorem adjJoint {x y : Params → C3}
    (a : ∀ k, ContDiffAt ℝ 1 (fun s => x s k) 0)
    (b : ∀ k, ContDiffAt ℝ 1 (fun s => y s k) 0) (k : Fin 3) :
    ContDiffAt ℝ 1 (fun s => adj (x s) (y s) k) 0 := by
  fin_cases k <;> simp [adj] <;> fun_prop

theorem lapJoint {x : Params → CubicSite → C3}
    (a : ∀ i k, ContDiffAt ℝ 1 (fun s => x s i k) 0) (i : CubicSite) (k : Fin 3) :
    ContDiffAt ℝ 1 (fun s => lap (x s) i k) 0 := by
  unfold lap scalarC19Laplacian
  fun_prop

theorem densityJoint {x : Params → C3}
    (h : ∀ k, ContDiffAt ℝ 1 (fun s => x s k) 0) :
    ContDiffAt ℝ 1 (fun s => density (x s)) 0 := by
  simp only [density,Complex.normSq_apply]
  fun_prop

set_option maxHeartbeats 600000 in
theorem nextJoint {x y : Params → Q} (h : jointRows x) (g : jointRows y) :
    jointRows (fun s => advance Wave.tick (x s) (y s)) := by
  have w := lapJoint (x:=fun s => W (y s)) (areaJoint g)
  have l := lapJoint (x:=fun s => (y s).chi) g.1
  obtain ⟨ac,ap⟩ := h
  obtain ⟨bc,bp⟩ := g
  constructor <;> intro i k
  all_goals
    have c := densityJoint (x:=fun s => (y s).chi i) (bc i)
    have p := densityJoint (x:=fun s => (y s).psi i) (bp i)
  · have z := adjJoint (x:=fun s => (y s).psi i) (y:=fun s => lap (W (y s)) i) (bp i) (w i) k
    simp only [advance,advanceRow,kickC,c3Add,c3ScaleReal]
    fun_prop
  · have z := adjJoint (x:=fun s => (y s).chi i) (y:=fun s => lap (W (y s)) i) (bc i) (w i) k
    simp only [advance,advanceRow,kickP,c3Add,c3ScaleReal]
    fun_prop

end LightDeflection.Matter
