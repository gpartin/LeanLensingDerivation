import LightDeflection.CloudTest
import LightDeflection.BodyExtension
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

/-- Two adjacent sites, ordered from the outer to the inner end. -/
structure Link (i j : CubicSite) : Prop where
  near : nb i 15 = j
  ne : i ≠ j

theorem uniqueStep (i : CubicSite) : Function.Injective (nb i) := by
  intro d e h
  have z (k : Fin 3) : c19Coord k d = c19Coord k e := by
    have t := congrFun h k
    rw [stepAt,stepAt] at t
    exact add_left_cancel t
  exact (show ∀ a b : C19Neighbor, (∀ k, c19Coord k a = c19Coord k b) → a = b by decide) d e z

theorem singleTransfer (y : Q) (i : CubicSite) (d : C19Neighbor)
    (off : ∀ l, l ≠ i → l ≠ nb i d → W y l = 0) :
    (∑ e, -2*c19Weight e*flow y i (nb i e)) = -2*c19Weight d*flow y i (nb i d) := by
  rw [Finset.sum_eq_single d]
  · intro e _ ne
    by_cases z : nb i e = i
    · have v := flowRev y i i
      rw [z,show flow y i i = 0 by linarith,mul_zero]
    · rw [flowArea,off _ z (fun h => ne (uniqueStep i h))]
      simp
  · simp

variable {q r : ℕ → Q} {i j : CubicSite}

theorem firstStill (b : Dressed q r {i,j}) (start : q 1 = r 1) (l : CubicSite) :
    excess q r 1 l = excess q r 0 l := by
  apply sub_eq_zero.mp
  rw [excessStep b 0,start]
  have e (k) : flow (r 1) l k = 0 := by
    rw [flowArea,axialArea (b.aligned 1 l)]
    simp
  simp [e]

theorem counts (b : Dressed q r {i,j}) (p : Link i j)
    (start : q 1 = r 1) (off : ∀ l, l ∉ ({i,j} : Patch) → W (q 2) l = 0) :
    excess q r 2 i = excess q r 0 i - 2/19*flow (q 2) i j ∧
    excess q r 2 j = excess q r 0 j + 2/19*flow (q 2) i j ∧
    ∀ l, l ∉ ({i,j} : Patch) → excess q r 2 l = 0 := by
  have t : nb j (c19Reverse 15) = i := by rw [← p.near,reverseSite]
  have w : c19Weight 15 = 1 := by norm_num [c19Weight]
  have a := excessStep b 1 i
  have z := excessStep b 1 j
  rw [singleTransfer _ i 15 (fun l u v => off l (by simp [← p.near,u,v])),
    p.near,w,firstStill b start] at a
  rw [singleTransfer _ j (c19Reverse 15) (fun l u v => off l (by rw [t] at v; simp [u,v])),
    t,weightBack,w,flowRev _ i,firstStill b start] at z
  refine ⟨by linarith,by linarith,?_⟩
  intro l hl
  have e (k) : flow (q 2) l k = 0 := by
    rw [flowArea,off l hl]
    simp
  have m := excessStep b 1 l
  rw [chargeLag b 0 l hl] at m
  simpa [e] using m

theorem shortCenter (b : Dressed q r {i,j}) (p : Link i j)
    (start : q 1 = r 1) (off : ∀ l, l ∉ ({i,j} : Patch) → W (q 2) l = 0)
    (u : Shape) :
    center u {i,j} q r 1 = center u {i,j} q r 0 ∧
    center u {i,j} q r 2 - center u {i,j} q r 1 =
      ((2/19) * (u j-u i) * flow (q 2) i j) / amount {i,j} q r := by
  have a := counts b p start off
  have z : moment (reach {i,j} 2) u q r 2 = moment {i,j} u q r 2 := by
    symm
    apply Finset.sum_subset (reachMono {i,j} (show 0 ≤ 2 by decide))
    intro l _ hl
    rw [a.2.2 l hl,mul_zero]
  unfold center
  rw [laggedMoment b 0,z]
  simp only [reach,moment,Finset.sum_pair p.ne,firstStill b start,a.1,a.2.1]
  refine ⟨trivial,?_⟩
  ring

end LightDeflection.Matter
