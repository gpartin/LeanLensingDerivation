import LightDeflection.PulseNative
noncomputable section
namespace LightDeflection.PulseSpeed
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes

open LeanEinstein.Stage2
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1200000

abbrev BathData := (CubicSite → ℝ) × (CubicSite → ℝ)
def bathAt (σ : ℝ) (j : CubicSite) : BathData :=
  (fun i => rad σ (j+i), fun i => pop σ (j+i))
def bathRef : BathData := (rad 0,pop 0)

theorem bathLimit (σ : ℝ) : Tendsto (bathAt σ) cofinite (𝓝 bathRef) := by
  have k (i : CubicSite) : Tendsto (fun j => c19SliceKernel (j+i)) cofinite (𝓝 0) :=
    kernel_decay.comp (show Function.Injective (fun j => j+i) from
      fun _ _ h => add_right_cancel h).tendsto_cofinite
  apply Tendsto.prodMk_nhds
  · apply tendsto_pi_nhds.mpr
    intro i
    simpa [bathRef,rad,radius] using! ((k i).const_mul σ).const_sub χref
  · apply tendsto_pi_nhds.mpr
    intro i
    have f : Continuous (fun x : ℝ => K-w ((radius σ x)^2)) := by unfold w radius; fun_prop
    have a : Tendsto (fun j => K-w ((radius σ (c19SliceKernel (j+i)))^2))
        cofinite (𝓝 (pop 0 i)) := by
      simpa [pop,population,radius] using! f.continuousAt.tendsto.comp (k i)
    apply a.congr'
    filter_upwards [(show Function.Injective (fun j => j+i) from fun _ _ h =>
      add_right_cancel h).tendsto_cofinite.eventually (show ∀ᶠ j : CubicSite in cofinite, j ≠ 0 from
        eventually_cofinite_ne 0)] with j hj
    have l : FlatClock.L c19SliceKernel (j+i) = 0 := by
      rw [show FlatClock.L c19SliceKernel (j+i) = _ from c19_slice_kernel_fundamental _,ite_eq_right hj]
    simp [pop,population,l]

def launchIn (X : BathData) (q : History) (n : ℕ) (s : ℝ) : Q :=
  ⟨fun i => ![(s:ℂ)*(q n).psi i 0,0,
     V2.clockAmplitude (X.2 i) (1/19) (X.1 i^2+X.2 i) n * haloDirection 2],
   fun i => ![(s:ℂ)*(q n).chi i 0,0,
     V2.clockAmplitude 1 (1/19) K n * ((X.1 i:ℂ)*haloDirection 2)]⟩

theorem shiftedSeed (σ : ℝ) (j i : CubicSite) (q : History) (n : ℕ) (s : ℝ) :
    (launchIn (bathAt σ j) q n s).chi i 2 = (history σ n).chi (j+i) 2 ∧
    (launchIn (bathAt σ j) q n s).psi i 2 = (history σ n).psi (j+i) 2 := ⟨rfl,rfl⟩

def runIn (X : BathData) (q : History) (s : ℝ) :=
  evolve Wave.tick (launchIn X q 0 s) (launchIn X q 1 s)

def continuousData (X : BathData → Q) :=
  (∀ i k, Continuous (fun b => (X b).chi i k)) ∧
  (∀ i k, Continuous (fun b => (X b).psi i k))

theorem seedContinuous (q : History) (n : ℕ) (s : ℝ) :
    continuousData (fun b => launchIn b q n s) := by
  constructor <;> intro i k <;> fin_cases k <;>
    simp [launchIn,V2.clockAmplitude,V2.harmonicPhaseStep,V2.centeredPhaseRateSq,
      Complex.mk_eq_add_mul_I] <;> fun_prop

private theorem adjC {f g : BathData → C3}
    (u : ∀ k, Continuous (fun b => f b k)) (v : ∀ k, Continuous (fun b => g b k))
    (k : Fin 3) : Continuous (fun b => adj (f b) (g b) k) := by
  fin_cases k <;> simp [adj] <;> fun_prop

private theorem densC {f : BathData → C3} (u : ∀ k, Continuous (fun b => f b k)) :
    Continuous (fun b => density (f b)) := by
  simp only [density,Complex.normSq_apply]; fun_prop

private theorem contNext {X Y : BathData → Q} (x : continuousData X) (y : continuousData Y) :
    continuousData (fun b => LightDeflection.Dynamic.advance Wave.tick (X b) (Y b)) := by
    obtain ⟨ac,ap⟩ := (show continuousData X from x)
    obtain ⟨bc,bp⟩ := (show continuousData Y from y)
    have g (i k) : Continuous (fun b => W (Y b) i k) := by
      fin_cases k <;> simp [W,wedge] <;> fun_prop
    have u (i k) : Continuous (fun b => LightDeflection.Dynamic.lap (W (Y b)) i k) := by
      unfold LightDeflection.Dynamic.lap scalarC19Laplacian
      fun_prop
    have v (i k) : Continuous (fun b => LightDeflection.Dynamic.lap (Y b).chi i k) := by
      unfold LightDeflection.Dynamic.lap scalarC19Laplacian
      fun_prop
    constructor <;> intro i k
    all_goals
      have l := densC (f:=fun b => (Y b).chi i) (bc i)
      have p := densC (f:=fun b => (Y b).psi i) (bp i)
    · have j := adjC (f:=fun b => (Y b).psi i) (g:=fun b => LightDeflection.Dynamic.lap (W (Y b)) i) (bp i) (u i) k
      simp only [LightDeflection.Dynamic.advance,advanceRow,kickC,c3Add,c3ScaleReal]
      fun_prop
    · have j := adjC (f:=fun b => (Y b).chi i) (g:=fun b => LightDeflection.Dynamic.lap (W (Y b)) i) (bc i) (u i) k
      simp only [LightDeflection.Dynamic.advance,advanceRow,kickP,c3Add,c3ScaleReal]
      fun_prop

theorem runContinuous (q : History) (s : ℝ) (n : ℕ) :
    continuousData (fun b => runIn b q s n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact seedContinuous _ _ _
  | one => exact seedContinuous _ _ _
  | more n x y =>
    exact contNext x y

theorem farRead (σ : ℝ) (q : History) (s : ℝ) (n : ℕ) (i : CubicSite) :
    Tendsto (fun j => ‖(runIn (bathAt σ j) q s n).chi i 0‖ / |s|) cofinite
      (𝓝 (‖(shot q s n).chi i 0‖ / |s|)) :=
  (((runContinuous q s n).1 i 0).continuousAt.tendsto.comp (bathLimit σ)).norm.div_const _

end LightDeflection.PulseSpeed
