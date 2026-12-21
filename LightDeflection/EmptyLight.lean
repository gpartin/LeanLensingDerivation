import LightDeflection.EmptyForce
import LightDeflection.EmptyProbe
noncomputable section
namespace LightDeflection.EmptyFar
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000

open LightDeflection.Matter LightDeflection.Shortcuts
open LightDeflection.Dynamic.Flyby

theorem transverseFlat (a : Launch) (e : ℝ) (n : ℕ) (i : CubicSite) :
    HasDerivAt (fun s => (probe a e tailP s n).chi i 0) 0 0 := by
  have base := controlWave a e tailP (by intro j; norm_num [tailP,w,R])
  have init (m : ℕ) (j : CubicSite) :
      HasDerivAt (fun s => (waveSeed a e s m (tailP s)).chi j 0) 0 0 := by
    simpa [waveSeed,haloDirection,basis] using (hasDerivAt_const (0:ℝ) ((beam a e m).chi j 0))
  induction n using Nat.twoStepInduction generalizing i with
  | zero => exact init 0 i
  | one => exact init 1 i
  | more n u v =>
    have p (j : CubicSite) : (probe a e tailP 0 (n+1)).psi j = c3Zero := by rw [base]; rfl
    have c : density ((probe a e tailP 0 (n+1)).chi i) = 361 := by
      rw [base]; exact Wave.carrier_density (mode a) _
    have t := flatDrive (x:=fun s => probe a e tailP s (n+1)) (tailRegular a e _) i p c (v i)
    have w := quietBonds (fun s j => (probe a e tailP s (n+1)).chi j 0) v i
    have h := (((v i).const_mul 2).sub (u i)).add
      ((t.add (w.const_mul 2)).const_mul ((Wave.tick:ℂ)^2))
    simp_rw [fun s => forced (probeFree a e tailP s) n]
    simp only [advance,advanceRow,Carrier.kickSplit]
    simpa using! h

/-- Full nonlinear launch. Until the origin is in the dependence cone,
the first source derivative of the transverse component is zero. -/
theorem exteriorWave (a : Launch) (e : ℝ) (A : Patch) (n : ℕ) (i : CubicSite)
    (h : safe A n i) :
    HasDerivAt (fun s => (probe a e P s n).chi i 0) 0 0 ∧
    HasDerivAt (fun s => (probe a e P s (n+1)).chi i 0) 0 0 := by
  have c (s) := coneAgreement a e s A n i h
  exact ⟨(transverseFlat a e n i).congr_of_eventuallyEq
    (Eventually.of_forall fun s => congrFun (c s).1.2 0),
    (transverseFlat a e (n+1) i).congr_of_eventuallyEq
    (Eventually.of_forall fun s => congrFun (c s).2.2 0)⟩

end LightDeflection.EmptyFar
