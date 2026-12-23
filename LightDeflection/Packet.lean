import LightDeflection.Hits
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

abbrev Patch := Finset CubicSite

def vacuum : Q := ⟨fun _ => 0, fun _ => ![0,0,19]⟩

def prepared (a : Launch) (e : ℝ) (A : Patch) (n : ℕ) : Q :=
  ⟨fun _ => 0,fun i => if i ∈ A then (beam a e n).chi i else vacuum.chi i⟩

def source (a : Launch) (e : ℝ) (A : Patch) :=
  evolve Wave.tick (prepared a e A 0) (prepared a e A 1)

def packet (a : Launch) (e : ℝ) (A : Patch) (c : ℤ) (s : ℝ) :=
  cross c (source a e A) (Stage2.history s)

theorem launched (a : Launch) (e : ℝ) (A : Patch) (c : ℤ) (s : ℝ) :
    Stage1.FreelyEvolves Wave.tick (packet a e A c s) := free _ _ _

theorem reverseSite (i : CubicSite) (d : C19Neighbor) :
    nb (nb i d) (c19Reverse d) = i := by
  funext j
  change i j + c19Coord j d + c19Coord j (c19Reverse d) = i j
  rw [c19_reverse_coord]
  ring

def expand (A : Patch) := A ∪ A.biUnion fun i => Finset.univ.image (nb i)

def reach (A : Patch) : ℕ → Patch
  | 0 => A
  | n+1 => expand (reach A n)

theorem smaller {A : Patch} {i : CubicSite} (h : i ∉ expand A) : i ∉ A :=
  fun hi => h (Finset.mem_union_left _ hi)

theorem around {A : Patch} {i : CubicSite} (h : i ∉ expand A) (d : C19Neighbor) :
    nb i d ∉ A := by
  intro hj
  exact h (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨_,hj,Finset.mem_image.mpr ⟨_,Finset.mem_univ _,reverseSite i d⟩⟩))

theorem footprint {x y : ℕ → Q} {A : Patch}
    (hx : Stage1.FreelyEvolves Wave.tick x) (hy : Stage1.FreelyEvolves Wave.tick y)
    (start : ∀ i, i ∉ A → same (x 0) (y 0) i ∧ same (x 1) (y 1) i)
    (n : ℕ) (i : CubicSite) (h : i ∉ reach A n) :
    same (x n) (y n) i ∧ same (x (n+1)) (y (n+1)) i := by
  induction n generalizing i with
  | zero => exact start i h
  | succ n ih =>
    rw [reach] at h
    obtain ⟨u,v⟩ := ih i (smaller h)
    refine ⟨v,?_⟩
    rw [forced hx n,forced hy n]
    exact locality _ u v fun d => (ih _ (around h d)).2

theorem compact (a : Launch) (e : ℝ) (A : Patch) (c : ℤ) (s : ℝ)
    (n : ℕ) (i : CubicSite) (h : i ∉ reach A n) :
    let x := packet a e A c s
    let y := packet a e ∅ c s
    same (x n) (y n) i ∧ same (x (n+1)) (y (n+1)) i := by
  apply footprint (launched _ _ _ _ _) (launched _ _ _ _ _) _ n i h
  intro j hj
  simp [same,packet,cross,join,source,Stage1.InfiniteDynamics.evolve,prepared,hj]

theorem axialStep {x y : Q} (hx : ∀ i, axial x i) (hy : ∀ i, axial y i)
    (i : CubicSite) : axial (advance Wave.tick x y) i := by
  have hz : W y = 0 := funext fun j => axialArea (hy j)
  have dz : lap (0 : CubicSite → C3) i = 0 := by
    funext k
    simp [Stage1.InfiniteDynamics.lap,scalarC19Laplacian]
  have u : lap y.chi i 0 = 0 := by
    simp [Stage1.InfiniteDynamics.lap,scalarC19Laplacian,fun j => (hy j).1]
  have v : lap y.chi i 1 = 0 := by
    simp [Stage1.InfiniteDynamics.lap,scalarC19Laplacian,fun j => (hy j).2.1]
  obtain ⟨a,b,c,d⟩ := hx i
  obtain ⟨f,g,h,k⟩ := hy i
  simp [axial,advance_formula,advanceRow_formula,kickC_formula,kickP_formula,c3Add,c3ScaleReal,
    adj_formula, hz,dz,a,b,c,d,f,g,h,k,u,v]

theorem dark (a : Launch) (e : ℝ) (c : ℤ) (s : ℝ) (n : ℕ) :
    ∀ i, axial (packet a e ∅ c s n) i := by
  induction n using Nat.twoStepInduction with
  | zero | one =>
    intro i
    by_cases hi : depth i ≤ c
    · simp [axial,packet,cross,join,source,Stage1.InfiniteDynamics.evolve,prepared,vacuum,hi]
    · simpa [packet,cross,join,source,Stage1.InfiniteDynamics.evolve,hi,
      axial] using gravityAxial s _ i
  | more n h0 h1 =>
    rw [forced (launched a e ∅ c s) n]
    exact axialStep h0 h1

end LightDeflection.Dynamic
