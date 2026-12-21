import LightDeflection.BodyLink
import LightDeflection.BodyControl
import LightDeflection.BodyObstruction
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

/-- Charge second difference on a closed surface in the amplitude tangent.
The observation window must fit inside the prepared harmonic exterior. -/
def clearSurface (D A : Patch) (n : ℕ) :=
  ∀ i ∈ D, ∀ d, nb i d ∉ D → safe A (n+1) i ∧ safe A (n+1) (nb i d)

def observedStep (e v : ResponseField) (D : Patch) (n : ℕ) (s : ℝ) :=
  across D (fun i j => probeLink e v (n+1) i j s - probeLink e v n i j s)

theorem sustainedSurface {e v : ResponseField} {D A : Patch} {n : ℕ}
    (t : Tangent e v A) (h : surrounds D) (a : clearSurface D A n) :
    HasDerivAt (observedStep e v D n) (12*localScale/χref) 0 := by
  rw [← closedSum h localScale]
  unfold observedStep across
  apply HasDerivAt.fun_sum
  intro i hi
  apply HasDerivAt.fun_sum
  intro d _
  by_cases m : nb i d ∈ D
  · simp only [m,ite_true]
    exact hasDerivAt_const _ _
  · simp only [m,ite_false]
    obtain ⟨p,q⟩ := a i hi d m
    apply HasDerivAt.const_mul
    convert (linkRate t p q).sub (linkRate t (n:=n) p.1 q.1) using 1
    push_cast
    ring

theorem stage15B {e v : ResponseField} {D A : Patch} {n : ℕ}
    (t : Tangent e v A) (h : surrounds D) (a : clearSurface D A n) :
    let m := deriv (observedStep e v D n) 0
    m = deriv (measured D tuned) 0 ∧
      0.34288 < m*χref/12/F ∧ m*χref/12/F < 0.34289 := by
  have x : measures tuned localScale := fun i j u w => (twoReadings i j u w).1
  dsimp only
  rw [(sustainedSurface t h a).deriv,(calibration D h _ _ x).deriv]
  have eq : 12*localScale/χref*χref/12/F = localRatio := by
    unfold localRatio
    have p : (χref:ℝ) ≠ 0 := by norm_num
    field_simp
  rw [eq]
  exact ⟨rfl,ratioBounds.1,ratioBounds.2.1⟩

theorem oneMore {A : Patch} {i : CubicSite} (hi : i ∈ A) (d : C19Neighbor) :
    nb i d ∈ expand A :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨i,hi,Finset.mem_image.mpr ⟨d,Finset.mem_univ _,rfl⟩⟩)

theorem buffer (n : ℕ) (D : Patch) {i : CubicSite} (hi : i ∈ D)
    (away : i ∉ reach {0} n) : safe (reach D n) n i := by
  induction n generalizing D i with
  | zero =>
    refine ⟨hi,?_⟩
    simpa [reach] using away
  | succ n ih =>
    have e (m : ℕ) : reach D (m+1) = reach (expand D) m := by
      induction m with
      | zero => rfl
      | succ k h => exact congrArg expand h
    rw [e]
    exact ⟨ih _ (Finset.mem_union_left _ hi) (smaller away),
      fun d => ih _ (oneMore hi d) (around away d)⟩

/-- For each finite observation time one can choose finite buffers.
The same patch is not asserted to work indefinitely. -/
theorem windows (n : ℕ) : ∃ D A, surrounds D ∧ clearSurface D A n := by
  let D := reach {0} (n+2)
  have inn : (0:CubicSite) ∈ reach {0} (n+1) :=
    reachMono {0} (Nat.zero_le _) (show (0:CubicSite) ∈ reach {0} 0 by simp [reach])
  refine ⟨D,reach (expand D) (n+1),⟨Finset.mem_union_left _ inn,oneMore inn⟩,?_⟩
  intro i hi d out
  exact ⟨buffer _ _ (Finset.mem_union_left _ hi) (fun m => out (oneMore m d)),
    buffer _ _ (oneMore hi d) (smaller out)⟩

end LightDeflection.Matter
