import LightDeflection.Six
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

theorem mirrorScreen (j : CubicSite) :
    reflected (lateral j) (screen j) = screen j := by
  have m : mirror (lateral j) (lead j) = lead j := fixedMirror (leadSide j)
  have stable (i : CubicSite) (hi : i ∈ screen j) : mirror (lateral j) i ∈ screen j := by
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hi
    have eq : flipDir d ∈ six := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(flipFacts d).1.trans (Finset.mem_filter.mp hd).2⟩
    exact Finset.mem_image.mpr ⟨_,eq,by rw [endSite,endSite,mirroredNeighbor,m]⟩
  ext i
  constructor
  · intro hi
    obtain ⟨l,h,rfl⟩ := Finset.mem_image.mp hi
    exact stable _ h
  · exact fun h => Finset.mem_image.mpr ⟨_,stable i h,twice _ _⟩

theorem reachable {i j : CubicSite} (depthEq : depth i = depth j+3)
    (d v : C19Neighbor) (hit : nb (nb i d) v = j) : i ∈ screen j := by
  have r := congrArg depth hit
  rw [stepDepth,stepDepth,depthEq,← rise,← rise] at r
  have k : rise d + rise v = -3 := by omega
  have cases : ∀ l n, rise l + rise n = -3 →
      (l = 14 ∧ rise (c19Reverse n) = 1) ∨ (n = 14 ∧ rise (c19Reverse l) = 1) := by decide
  have path : nb (nb j (c19Reverse v)) (c19Reverse d) = i := by
    rw [← hit,reverseSite,reverseSite]
  rcases cases d v k with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · rw [commuteStep] at path
    exact Finset.mem_image.mpr ⟨c19Reverse v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,path⟩
  · exact Finset.mem_image.mpr ⟨c19Reverse d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,path⟩

theorem restOfPlane (a : Launch) (e : ℝ) {A : Patch} {j : CubicSite} (h : isolated A j)
    {s : ℝ} (hb : Bath (Stage2.history s)) (i : CubicSite)
    (hi : depth i = depth j + 3) (outside : i ∉ screen j)
    (axis : C19Neighbor → ℝ) :
    contrast a e A (depth j) s {i} 2 0 axis = 0 := by
  let q := packet a e A (depth j) s
  have t : Starting q j s ((beam a e 1).chi j 0) := initial a e h s
  have now : axial (q 2) i := packetCone a e A (depth j) hb 1 i (by omega)
  have no (v : C19Neighbor) : (q 2).chi (nb i v) 0 = 0 ∧ (q 2).psi (nb i v) 0 = 0 := by
    have d : depth j < depth (nb i v) := by rw [stepDepth]; have := (bounds v).1; omega
    have z (l) : nb (nb i v) l ≠ j := fun he => outside (reachable hi v l he)
    rw [firstField t _ d,firstMatter t hb _ d]
    simp [z,(hb.axis 2 (nb i v)).2.2.1]
  have zero (n : ℕ) (hn : n ∈ Finset.range 2) (d : C19Neighbor) :
      current q n 0 i d = 0 := by
    rw [Finset.mem_range] at hn
    interval_cases n
    · have m := toAxial (t.now i (by omega)) (hb.axis 1 i)
      have l := toAxial (t.now (nb i d) (by rw [stepDepth]; have := (bounds d).1; omega))
        (hb.axis 1 (nb i d))
      rw [current,quiet (q:=q) (n:=0) m,quiet (q:=q) (n:=0) l]; ring
    · rw [current,quiet (q:=q) (n:=1) now]
      simp [feed,pullC,pullP,adj_formula,wedge,(no d).1,(no d).2,dotR]
  rw [transverseOnly,window]
  apply Finset.sum_eq_zero
  intro n hn
  rw [Finset.sum_singleton,reading]
  change ∑ d, axis d * current q n 0 i d = _
  simp [zero n hn]

end LightDeflection.Dynamic
