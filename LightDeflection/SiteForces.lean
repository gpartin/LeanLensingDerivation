import LightDeflection.DrivePassage

noncomputable section
namespace LightDeflection.Dynamic.Links.Collective
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

abbrev Sites := CubicSite → ℂ
abbrev Pull := CubicSite → CubicSite → ℂ

/-- Signed force collected at a site, including both endpoint appearances. -/
def gather (D : Patch) (f : Pull) (r : CubicSite) : ℂ :=
  ∑ i ∈ D, ∑ d : C19Neighbor,
    ((sideways d * c19Weight d / 2 : ℝ) : ℂ) *
      ((if r = i then f i (nb i d) else 0) -
       (if r = nb i d then f (nb i d) i else 0))

def fluxOf (f : Pull) (v : Sites) (i : CubicSite) (d : C19Neighbor) :=
  c19Weight d * (dotR (f i (nb i d)) (v i) - dotR (f (nb i d) i) (v (nb i d))) / 2

private theorem dotSum {α : Type} (D : Finset α) (f : α → ℂ) (y : ℂ) :
    dotR (∑ i ∈ D, f i) y = ∑ i ∈ D, dotR (f i) y := by
  simp only [dotR,Finset.sum_mul,Complex.re_sum]

private theorem distribute (c : ℝ) (x y z : ℂ) :
    dotR ((c:ℂ)*(x-y)) z = c * (dotR x z - dotR y z) := by
  simp [dotR,Complex.mul_re,Complex.mul_im]; ring

private theorem placed (D : Patch) (r : CubicSite) (hr : r ∈ D) (a : ℂ) (v : Sites) :
    (∑ t ∈ D, dotR (if t = r then a else 0) (v t)) = dotR a (v r) := by
  rw [Finset.sum_eq_single_of_mem r hr]
  · simp
  · intro t _ ne
    simp [ne,dotR]

theorem gatherLaw (D : Patch) (f : Pull) (v : Sites) :
    (∑ r ∈ expand D, dotR (gather D f r) (v r)) =
    project (fluxOf f v) D sideways := by
  simp only [gather,dotSum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  have a : i ∈ expand D := Finset.mem_union_left _ hi
  have b : nb i d ∈ expand D := Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨i,hi,Finset.mem_image.mpr ⟨d,Finset.mem_univ _,rfl⟩⟩)
  simp only [distribute,← Finset.mul_sum,Finset.sum_sub_distrib,placed _ _ a,placed _ _ b,fluxOf]
  ring

abbrev Rows := Fin 3 → Sites

def rows (x : Q) (β : ℝ) (c : Fin 3) (i k : CubicSite) :=
  let z := -adj (x.psi i) (W x k) 0 / 361
  ![x.chi k 0 + (β:ℂ)*z, z, pullP x i k 0] c

def motionRows (a x : Q) (α β μ : ℝ) (c : Fin 3) (i : CubicSite) :=
  let z := (Wave.tick:ℂ)^2 * Screen.push .chi x i 0 +
    2 * (α:ℂ) * (x.chi i 0 - a.chi i 0) + (μ:ℂ)*x.chi i 0
  ![z, moveAt .chi a x i - (β:ℂ)*z, moveAt .psi a x i] c

def loads (D : Patch) (x : Q) (β : ℝ) : Rows := fun c => gather D (rows x β c)

def pairing (E : Patch) (L V : Rows) :=
  ∑ c, ∑ r ∈ E, dotR (L c r) (V c r)

def joint (D : Patch) (a x : Q) (α β μ : ℝ) :=
  pairing (expand D) (loads D x β) (motionRows a x α β μ)

theorem unpack (D : Patch) (a x : Q) (α β μ : ℝ) :
    joint D a x α β μ = project
      (fun i d => ∑ c, fluxOf (rows x β c) (motionRows a x α β μ c) i d) D sideways := by
  simp only [joint,pairing,loads,gatherLaw,project,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

end LightDeflection.Dynamic.Links.Collective
