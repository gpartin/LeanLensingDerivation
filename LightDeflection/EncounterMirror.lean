import LightDeflection.EncounterScan
import LightDeflection.PairLedger
noncomputable section
namespace LightDeflection.EmptyFar
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000

open LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes

variable (a : Launch) (e : ℝ) (A : Patch) {b : ℤ} {s : ℝ}

theorem fixedProfile (ok : b = 0 ∨ s = 0) (n : ℕ) (i : CubicSite) :
    (field s n).psi (mirror b i) = (field s n).psi i ∧
    (field s n).chi (mirror b i) = (field s n).chi i ∧ R s (mirror b i) = R s i := by
  have u : R s (mirror b i) = R s i ∧ P s (mirror b i) = P s i := by
    rcases ok with rfl | rfl
    · have m : mirror 0 i = c19SwapSite 1 i := by
        funext k; fin_cases k <;> simp [mirror,c19SwapSite,c19AxisSwap]; rfl
      have t : mirror 0 i = 0 ↔ i = 0 := by
        have z : mirror 0 0 = 0 := by funext k; fin_cases k <;> simp [mirror]
        exact ⟨fun h => by rw [← twice 0 i,h,z],fun h => by rw [h,z]⟩
      rw [m] at t
      simp only [P,source,t,R,m,c19_slice_kernel_swap,and_self]
    · simp [R,P]
  simp only [field,rotatingLayers,u.1,u.2,and_self]

theorem mirrorPulse (sym : reflected b A = A) (ok : b = 0 ∨ s = 0) (n : ℕ) :
    finiteWave a e A s n = viewed b (finiteWave a e A s n) := by
  have init (m : ℕ) : seeded a e s A m = viewed b (seeded a e s A m) := by
    have eq (x y : Q) (u : ∀ i, x.psi i = y.psi i) (v : ∀ i, x.chi i = y.chi i) : x = y := by
      cases x; cases y; congr 1 <;> exact funext (by assumption)
    apply eq <;> intro i
    · exact (fixedProfile ok m i).1.symm
    · have h : mirror b i ∈ A ↔ i ∈ A := by simpa only [sym] using flipMember b A i
      have r := (fixedProfile ok m i).2
      have t : s*c19SliceKernel (mirror b i) = s*c19SliceKernel i := by
        have z := r.2; unfold R at z; linarith
      simp only [viewed,Function.comp_apply,seeded,h,waveSeed,samePhase,t,r.1]
  induction n using Nat.twoStepInduction with
  | zero => exact init 0
  | one => exact init 1
  | more m u v =>
    rw [forced (finiteFree a e A s) m,← mirrorAdvance]
    exact congrArg₂ (advance Wave.tick) u v

theorem mirrorBand (sym : reflected b A = A) (n : ℕ) (t : ℤ) :
    reflected b ((reach A n).filter (fun j => depth j = t)) =
      (reach A n).filter (fun j => depth j = t) := by
  have inc (m) (i) (h : i ∈ reach A m) : mirror b i ∈ reach A m := by
    induction m generalizing i with
    | zero => exact (show mirror b i ∈ A by rw [← sym]; exact (flipMember b A i).mpr h)
    | succ m ih =>
      rcases Finset.mem_union.mp h with u|u
      · exact Finset.mem_union_left _ (ih i u)
      obtain ⟨j,hj,r⟩ := Finset.mem_biUnion.mp u
      obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp r
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨_,ih j hj,Finset.mem_image.mpr ⟨flipDir d,Finset.mem_univ _,(mirroredNeighbor b j d).symm⟩⟩)
  ext i
  have h := flipMember b ((reach A n).filter (fun j => depth j = t)) (mirror b i)
  have v : mirror b i ∈ reach A n ↔ i ∈ reach A n :=
    ⟨fun u => by simpa only [twice] using inc n _ u,inc n i⟩
  simpa only [twice,Finset.mem_filter,v,sameDepth] using h

end LightDeflection.EmptyFar
