import LightDeflection.StandardLimit
import LightDeflection.BodyCore

noncomputable section
namespace LightDeflection.Shortcuts
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Matter

open LeanEinstein.Stage2
open scoped LeanEinstein.Stage2

/-- Compare a vacuum site with a populated axial site at equal χ data.
No restriction on the vacuum site's neighboring Ψ values. -/
theorem removal (h : ℝ) (old x y : Q) (i : CubicSite)
    (hx : x.psi i = c3Zero) (hy : ∀ j, axial y j)
    (eq : x.chi = y.chi) (k : Fin 3) :
    (advance h old x).chi i k - (advance h old y).chi i k =
    (h:ℂ)^2 * (density (y.psi i):ℂ) * y.chi i k := by
  have z : W y = fun _ => 0 := funext (fun j => axialArea (hy j))
  have l : lap (W y) i = 0 := by
    funext j
    simp [z,lap,scalarC19Laplacian]
  have u : ∀ a, adj c3Zero a = 0 := by
    intro a
    funext j
    fin_cases j <;> simp [adj,c3Zero]
  have v : ∀ a, adj a 0 = 0 := by
    intro a
    funext j
    fin_cases j <;> simp [adj]
  have d : density c3Zero = 0 := by simp [density,c3Zero]
  simp only [advance,advanceRow,kickC,hx,eq,c3Add,c3ScaleReal,l,u,v,d,Pi.zero_apply]
  push_cast
  ring

theorem noVacuumReplacement :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ n : ℕ, ∀ i : CubicSite, ∀ q : ℕ → Q,
      Stage1.FreelyEvolves (1/19) q →
      (q n).chi = (history s n).chi →
      (q (n+1)).chi = (history s (n+1)).chi →
      (q (n+1)).psi i = c3Zero →
      (q (n+2)).chi i 2 ≠ (history s (n+2)).chi i 2 := by
  filter_upwards [environment,point_histories] with s b p
  intro n i q h e f g
  have a := removal (1/19) (history s n) (q (n+1)) (history s (n+1)) i g
    (gravityAxial s (n+1)) f 2
  have k : (advance (1/19) (q n) (q (n+1))).chi i 2 =
      (advance (1/19) (history s n) (q (n+1))).chi i 2 := by
    simp only [advance,advanceRow,e]
  rw [forced h n,forced p.1 n,k]
  apply sub_ne_zero.mp
  rw [a]
  have c : (history s (n+1)).chi i 2 ≠ 0 :=
    norm_pos_iff.mp (lt_trans (by norm_num : (0:ℝ)<14) (b.1.radius (n+1) i).1)
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr
    ((p.2 (n+1)).1 i).ne')) c

end LightDeflection.Shortcuts
