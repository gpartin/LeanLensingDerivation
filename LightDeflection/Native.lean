import C19Core.Extensions.Incident

/-! Unrestricted time evolution on the infinite C19 lattice.
Uses the incident slope from Core. The two-layer proof follows the
pattern of LeanDarkMatterDerivation/Base, without its polarization restriction. -/
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

abbrev Q := State CubicSite
abbrev nb := infiniteGeometry.neighbor
def lap (f : CubicSite → C3) (i : CubicSite) : C3 :=
  fun k => scalarC19Laplacian infiniteGeometry (fun j => f j k) i
def W (q : Q) (i : CubicSite) := wedge (q.chi i) (q.psi i)

def adj (a g : C3) : C3 :=
  ![-star (a 1)*g 0-star (a 2)*g 1, star (a 0)*g 0-star (a 2)*g 2,
    star (a 0)*g 1+star (a 1)*g 2]

theorem adjoint (c p g u v : C3) :
    c3RealPair g (c3Add (wedge v p) (wedge c u)) =
      c3RealPair (adj c g) u - c3RealPair (adj p g) v := by
  simp [c3RealPair,c3Add,wedge,adj,Fin.sum_univ_succ,Complex.mul_re,Complex.mul_im]
  ring

def kickP (p c g : C3) : C3 :=
  c3Add (c3ScaleReal (-(density c + density p)) p)
    (c3ScaleReal (-2/361) (adj c g))

def kickC (p c g l : C3) : C3 :=
  c3Add (c3ScaleReal (-(density p+3*(density c-361)^5/19^8)) c)
    (c3Add (c3ScaleReal (2/361) (adj p g)) (c3ScaleReal (-2) l))

def advanceRow (h : ℝ) (x y a : C3) : C3 :=
  fun j => 2*y j-x j+(h:ℂ)^2*a j

def advance (h : ℝ) (old q : Q) : Q :=
  ⟨fun i => advanceRow h (old.psi i) (q.psi i) (kickP (q.psi i) (q.chi i) (lap (W q) i)),
   fun i => advanceRow h (old.chi i) (q.chi i)
     (kickC (q.psi i) (q.chi i) (lap (W q) i) (lap q.chi i))⟩

def evolve (h : ℝ) (x y : Q) : ℕ → Q
  | 0 => x
  | 1 => y
  | n+2 => advance h (evolve h x y n) (evolve h x y (n+1))

private theorem row (h : ℝ) (x y a u : C3) :
    c3RealPair (fun j => advanceRow h x y a j - 2*y j+x j) u =
      h^2 * c3RealPair a u := by
  rw [← c3_real_pair_scale_left]
  congr 1
  funext j
  unfold advanceRow c3ScaleReal
  push_cast
  ring

private theorem add (x y u : C3) :
    c3RealPair (c3Add x y) u = c3RealPair x u + c3RealPair y u :=
  c3_real_pair_add_left _ _ _

theorem native (h : ℝ) (old q : Q) :
    EulerStepForSitePotential (Stage1.incidentPotential infiniteGeometry) 1 h
      old q (advance h old q) := by
  intro i u v
  simp only [← Stage1.incident_is_native]
  have hd := v37_site_slope 19 q i u v
  dsimp only at hd
  rw [spring_empty_force_pair,adjoint] at hd
  have hw := (((density_line_hasDerivAt (q.chi i) v).sub_const ((19:ℝ)^2)).pow 6).div_const
    (4*(19:ℝ)^8)
  refine ⟨_,hd.fun_add hw,?_⟩
  have line : c3Line (q.chi i) v 0 = q.chi i := by
    funext k; simp [c3Line,c3Add,c3ScaleReal]
  rw [line]
  simp only [advance,row,kickP,kickC,add,c3_real_pair_scale_left]
  unfold lap W
  ring

theorem free (h : ℝ) (x y : Q) : Stage1.FreelyEvolves h (evolve h x y) := by
  intro n
  rw [evolve]
  exact native h _ _

private theorem separate (a b x : C3)
    (h : ∀ u, c3RealPair (fun j => a j+x j) u = c3RealPair (fun j => b j+x j) u) :
    a=b := by
  funext j
  have r := h (fun k => if k=j then 1 else 0)
  have s := h (fun k => if k=j then Complex.I else 0)
  fin_cases j <;> apply Complex.ext <;>
    simp [c3RealPair,Fin.sum_univ_succ,Complex.mul_re] at r s ⊢ <;> assumption

theorem forced {h : ℝ} {q : ℕ → Q} (hq : Stage1.FreelyEvolves h q) (n : ℕ) :
    q (n+2) = advance h (q n) (q (n+1)) := by
  let a := q (n+2)
  let b := advance h (q n) (q (n+1))
  have eq (i : CubicSite) (u v : C3) :
      c3RealPair (fun j => a.psi i j-2*(q (n+1)).psi i j+(q n).psi i j) u +
      c3RealPair (fun j => a.chi i j-2*(q (n+1)).chi i j+(q n).chi i j) v =
      c3RealPair (fun j => b.psi i j-2*(q (n+1)).psi i j+(q n).psi i j) u +
      c3RealPair (fun j => b.chi i j-2*(q (n+1)).chi i j+(q n).chi i j) v := by
    obtain ⟨g,d,e⟩ := hq n i u v
    obtain ⟨g',d',e'⟩ := native h (q n) (q (n+1)) i u v
    rw [d.unique d'] at e
    dsimp [a,b]
    linarith only [e,e']
  have z (v : C3) : c3RealPair v 0 = 0 := by simp [c3RealPair]
  have ep : a.psi = b.psi := by
    funext i
    apply separate _ _ (fun j => -2*(q (n+1)).psi i j+(q n).psi i j)
    intro u
    simpa only [z,add_zero,sub_eq_add_neg,neg_mul,add_assoc] using eq i u 0
  have ec : a.chi = b.chi := by
    funext i
    apply separate _ _ (fun j => -2*(q (n+1)).chi i j+(q n).chi i j)
    intro v
    simpa only [z,zero_add,sub_eq_add_neg,neg_mul,add_assoc] using eq i 0 v
  exact congrArg₂ (fun p c => (⟨p,c⟩ : Q)) ep ec

end LightDeflection.Dynamic
