import LightDeflection.EncounterScale
import LightDeflection.EncounterLoad
noncomputable section
namespace LightDeflection.EmptyFar
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000

def beginLayer (a : Launch) (e : ℝ) (A : Patch) (s : ℝ) (n : ℕ) : Q :=
  ⟨seedPsi s n,(seeded a e s A n).chi⟩

def run (a : Launch) (e : ℝ) (A : Patch) (s : ℝ) : ℕ → Q
  | 0 => beginLayer a e A s 0
  | 1 => beginLayer a e A s 1
  | n+2 => normalizedStep s (run a e A s n) (run a e A s (n+1))

theorem initialMatch (a : Launch) (e : ℝ) (A : Patch) (s : ℝ) (hs : 0 ≤ s) (n : ℕ) :
    restoreMatter (Real.sqrt s) (beginLayer a e A s n) = seeded a e s A n := by
  simp only [restoreMatter,beginLayer,seeded]
  rw [funext (restoreSeed s hs n)]

theorem restoreRun (a : Launch) (e : ℝ) (A : Patch) (s : ℝ) (hs : 0 ≤ s) (n : ℕ) :
    finiteWave a e A s n = restoreMatter (Real.sqrt s) (run a e A s n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact (initialMatch a e A s hs 0).symm
  | one => exact (initialMatch a e A s hs 1).symm
  | more n u v =>
    rw [forced (finiteFree a e A s) n,u,v,scaledStep,Real.sq_sqrt hs,run]

theorem beginRegular (a : Launch) (e : ℝ) (A : Patch) (n : ℕ) :
    regular (fun s => beginLayer a e A s n) := by
  refine ⟨?_,psiRegular n⟩
  intro i k
  by_cases h : i ∈ A
  · simp only [beginLayer,seeded,ite_eq_left h,waveSeed]
    fun_prop
  · simp only [beginLayer,seeded,ite_eq_right h,field,rotatingLayers,c3ScaleComplex,c3ScaleReal,R]
    fun_prop

theorem stepRegular {x y : ℝ → Q} (h : regular x) (g : regular y) :
    regular (fun s => normalizedStep s (x s) (y s)) := by
  have w := lapSmooth (x:=fun s => W (y s)) (areaSmooth g)
  have l := lapSmooth (x:=fun s => (y s).chi) g.1
  obtain ⟨ac,ap⟩ := h
  obtain ⟨bc,bp⟩ := g
  constructor <;> intro i k
  all_goals
    have c := densitySmooth (x:=fun s => (y s).chi i) (bc i)
    have p := densitySmooth (x:=fun s => (y s).psi i) (bp i)
    have v := adjSmooth (x:=fun s => (y s).psi i) (y:=fun s => lap (W (y s)) i) (bp i) (w i) k
    have z := adjSmooth (x:=fun s => (y s).chi i) (y:=fun s => lap (W (y s)) i) (bc i) (w i) k
    simp only [normalizedStep]
    fun_prop

theorem allRegular (a : Launch) (e : ℝ) (A : Patch) (n : ℕ) :
    regular (fun s => run a e A s n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact beginRegular a e A 0
  | one => exact beginRegular a e A 1
  | more n u v =>
    simp only [run]
    exact stepRegular (x:=fun s => run a e A s n) (y:=fun s => run a e A s (n+1)) u v

end LightDeflection.EmptyFar
