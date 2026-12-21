import LightDeflection.EncounterReg
noncomputable section
namespace LightDeflection.EmptyFar
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000

open LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes

variable (a : Launch) (e : ℝ) (A : Patch)

theorem darkOutside {s : ℝ} (hs : Valid s) (n : ℕ) (i : CubicSite)
    (h : i ∉ reach A n) :
    Carrier.amp (finiteWave a e A s) n i = 0 ∧
    Carrier.amp (finiteWave a e A s) (n+1) i = 0 := by
  have t := undisturbed a e A s hs n i h
  simp [Carrier.amp,t.1.2,t.2.2,(readings s hs n i).2.1,(readings s hs (n+1) i).2.1,
    c3ScaleReal,haloDirection,basis]

theorem noLostFlow {s : ℝ} (hs : Valid s) (n : ℕ) (i : CubicSite)
    (h : i ∉ reach A (n+2)) (d : C19Neighbor) :
    Carrier.flow (finiteWave a e A s) n i d = 0 := by
  have u := darkOutside a e A hs n i (smaller (smaller h))
  have v := darkOutside a e A hs (n+1) i (smaller h)
  have w := darkOutside a e A hs n _ (smaller (around h d))
  have x := darkOutside a e A hs (n+1) _ (around h d)
  simp [Carrier.flow,Carrier.flux,u.1,u.2,v.2,w.1,w.2,x.2,dotR]

theorem everyBond (n : ℕ) (i : CubicSite) (d : C19Neighbor) :
    DifferentiableAt ℝ (fun s => Carrier.flow (run a e A s) n i d) 0 := by
  have u (m : ℕ) (l : CubicSite) : DifferentiableAt ℝ (fun s => Carrier.amp (run a e A s) m l) 0 :=
    (allRegular a e A m).1 l 0
  unfold Carrier.flow Carrier.flux dotR
  simp only [Complex.normSq_apply, Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im]
  fun_prop

/-- Full transverse width. Select the longitudinal layer by its depth. -/
def layerFlow (q : ℕ → Q) (t : ℤ) (axis : C19Neighbor → ℝ) (n : ℕ) :=
  ∑ i ∈ (reach A (n+2)).filter (fun j => depth j = t), ∑ d,
    axis d * Carrier.flow q n i d

theorem smoothLayer (t : ℤ) (axis : C19Neighbor → ℝ) (n : ℕ) :
    DifferentiableAt ℝ (fun s => layerFlow A (run a e A s) t axis n) 0 := by
  apply DifferentiableAt.fun_sum
  intro i _
  exact DifferentiableAt.fun_sum (fun d _ => (everyBond a e A n i d).const_mul (axis d))

theorem actualLayer (t : ℤ) (axis : C19Neighbor → ℝ) (n : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    layerFlow A (finiteWave a e A s) t axis n = layerFlow A (run a e A s) t axis n := by
  simp only [layerFlow,Carrier.flow,Carrier.amp,restoreRun a e A s hs,restoreMatter]

end LightDeflection.EmptyFar
