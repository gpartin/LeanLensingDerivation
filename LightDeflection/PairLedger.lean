import LightDeflection.OutwardRate
noncomputable section
namespace LightDeflection.Dynamic.Links
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

abbrev Reading := CubicSite → C19Neighbor → ℝ

/-- Positive means net outward in the V1 lateral convention. Each term
uses the same orientation at the two mirror-related receivers. -/
def duo (j : CubicSite) (d v : C19Neighbor) (F : Reading) :=
  sideways v * (F (endSite j d) v - F (endSite j (flipDir d)) (flipDir v))

theorem sideFlip (v : C19Neighbor) : sideways (flipDir v) = -sideways v := by
  have h : c19Coord 1 (flipDir v) = c19Coord 2 v ∧ c19Coord 2 (flipDir v) = c19Coord 1 v := by
    revert v; decide
  rw [sideways,sideways,h.1,h.2]
  ring

theorem pairedSum (j : CubicSite) (F : Reading) :
    project F (screen j) sideways = ∑ d ∈ outerThree, ∑ v, duo j d v F := by
  rw [project,screen,Finset.sum_image (endInjective j).injOn,pairSix]
  apply Finset.sum_congr rfl
  intro d _
  have t := Equiv.sum_comp flipDir (fun v => sideways v * F (endSite j (flipDir d)) v)
  rw [← t,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  rw [sideFlip,duo]
  ring

def pairTick (q : History) (j : CubicSite) (d v : C19Neighbor) (n : ℕ) :=
  duo j d v (current q n 0)

/-- Pairs are formed before the sum over directions or sites. -/
theorem allTicks (q : History) (j : CubicSite) (n : ℕ) :
    Screen.tickSide q j n = ∑ d ∈ outerThree, ∑ v, pairTick q j d v n :=
  pairedSum j (current q n 0)

theorem split (q : History) (j : CubicSite) (d v : C19Neighbor) (n : ℕ) :
    pairTick q j d v n = duo j d v (halfLink q n) +
      duo j d v (halfLink q (n+1)) + duo j d v (mixedLink q n) := by
  unfold pairTick duo
  rw [splitLink,splitLink]
  ring


/-- The two receivers of one mirror pair are themselves neighbors. -/
theorem across (j : CubicSite) {d : C19Neighbor} (hd : d ∈ outerThree) :
    nb (endSite j d) 15 = endSite j (flipDir d) := by
  have h : ∀ t ∈ outerThree, ∀ k : Fin 3,
      c19Coord k t + c19Coord k 15 = c19Coord k (flipDir t) := by decide
  funext k
  simp only [endSite,stepAt,add_assoc,h d hd]

/-- This one physical bond occurs at both endpoints in the V1 directional
sum. Both the lateral projection and the oriented current reverse. -/
theorem crossPair (q : History) (j : CubicSite) {d : C19Neighbor} (hd : d ∈ outerThree)
    (n : ℕ) : pairTick q j d 15 n = 4 * current q n 0 (endSite j d) 15 := by
  have h := reverseCurrent q n 0 (endSite j d) 15
  rw [across j hd,show c19Reverse 15 = flipDir 15 by decide] at h
  rw [pairTick,duo,h,show sideways 15 = 2 by norm_num [sideways,c19Coord]]
  ring

/-- No unpaired source-off contribution is hidden by summing the screen. -/
theorem offPair (a : Launch) (e : ℝ) (j : CubicSite) (d v : C19Neighbor) (n : ℕ) :
    pairTick (along a e j 0) j d v n = 0 := by
  have eq (k : ℕ) : along a e j 0 k = viewed (lateral j) (along a e j 0 k) := by
    have p := packetMirror a e (tandem j) (depth j) (b:=lateral j) (s:=0) (Or.inr rfl) k
    rw [tandemSymmetry] at p
    exact p
  have m : mirror (lateral j) (endSite j d) = endSite j (flipDir d) := by
    rw [endSite,mirroredNeighbor,fixedMirror (leadSide j)]
    rfl
  have c := currentMirror eq n 0 (endSite j d) v
  rw [m] at c
  rw [pairTick,duo,c,sub_self,mul_zero]

end LightDeflection.Dynamic.Links
