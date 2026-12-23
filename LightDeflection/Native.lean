import C19Core.Extensions.InfiniteDynamics

/-! Unrestricted time evolution on the infinite C19 lattice.
Uses the shared incident gradients, centered update and Cauchy history from Core. -/

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Values of both complex vector fields on one time layer. -/
abbrev Q := Stage1.InfiniteDynamics.Field
/-- Site reached by one of the eighteen noncentral stencil directions. -/
abbrev nb := infiniteGeometry.neighbor

/-- Componentwise weighted C19 spatial difference on the infinite lattice. -/
abbrev lap (f : CubicSite → C3) (i : CubicSite) : C3 := Stage1.InfiniteDynamics.lap f i

/-- Oriented area formed by χ and Ψ at a site. -/
abbrev W (q : Q) (i : CubicSite) : C3 := Stage1.InfiniteDynamics.W q i

/-- Adjoint of the wedge map with its first vector held fixed. -/
abbrev adj (a g : C3) : C3 := Stage1.InfiniteDynamics.adj a g

/-- History determined recursively by two initial layers and a fixed time step. -/
abbrev evolve (h : ℝ) (x y : Q) : ℕ → Q := Stage1.InfiniteDynamics.evolve h x y

theorem adj_formula (a g : C3) : adj a g =
    ![-star (a 1)*g 0-star (a 2)*g 1, star (a 0)*g 0-star (a 2)*g 2,
      star (a 0)*g 1+star (a 1)*g 2] := by
  funext j
  fin_cases j <;> rfl

theorem adjoint (c p g u v : C3) :
    c3RealPair g (c3Add (wedge v p) (wedge c u)) =
      c3RealPair (adj c g) u - c3RealPair (adj p g) v :=
  Stage1.InfiniteDynamics.area_pair p c g u v

/-- Matter acceleration, the negative incident energy gradient. -/
def kickP (p c g : C3) : C3 :=
  c3ScaleReal (-1) (Stage1.InfiniteDynamics.matterGradient p c g)

theorem kickP_formula (p c g : C3) : kickP p c g =
    c3Add (c3ScaleReal (-(density c + density p)) p)
      (c3ScaleReal (-2/361) (adj c g)) := by
  funext j
  simp [kickP, Stage1.InfiniteDynamics.matterGradient, c3Add, c3ScaleReal]
  norm_num
  ring

/-- Regulator acceleration, the negative incident energy gradient. -/
def kickC (p c g l : C3) : C3 :=
  c3ScaleReal (-1) (Stage1.InfiniteDynamics.regulatorGradient p c g l)

theorem kickC_formula (p c g l : C3) : kickC p c g l =
    c3Add (c3ScaleReal (-(density p+3*(density c-361)^5/19^8)) c)
      (c3Add (c3ScaleReal (2/361) (adj p g)) (c3ScaleReal (-2) l)) := by
  funext j
  simp [kickC, Stage1.InfiniteDynamics.regulatorGradient, c3Add, c3ScaleReal]
  norm_num
  ring

/-- Centered second-order update for one vector in the acceleration convention. -/
def advanceRow (h : ℝ) (x y a : C3) : C3 :=
  Stage1.InfiniteDynamics.advance h x y (c3ScaleReal (-1) a)

theorem advanceRow_formula (h : ℝ) (x y a : C3) :
    advanceRow h x y a = fun j => 2*y j-x j+(h:ℂ)^2*a j := by
  funext j
  simp [advanceRow, Stage1.InfiniteDynamics.advance, c3ScaleReal]

/-- Simultaneous update of both fields at every site. -/
abbrev advance (h : ℝ) (old q : Q) := Stage1.InfiniteDynamics.next h old q

theorem advance_formula (h : ℝ) (old q : Q) :
    advance h old q =
      ⟨fun i => advanceRow h (old.psi i) (q.psi i) (kickP (q.psi i) (q.chi i) (lap (W q) i)),
       fun i => advanceRow h (old.chi i) (q.chi i)
         (kickC (q.psi i) (q.chi i) (lap (W q) i) (lap q.chi i))⟩ := by
  unfold advance Stage1.InfiniteDynamics.next
  congr 1 <;> funext i j <;>
    simp [Stage1.InfiniteDynamics.advance, Stage1.InfiniteDynamics.gradP,
      Stage1.InfiniteDynamics.gradC, Stage1.InfiniteDynamics.areaLap,
      advanceRow, kickP, kickC, c3ScaleReal]

theorem native (h : ℝ) (old q : Q) :
    EulerStepForSitePotential (Stage1.incidentPotential infiniteGeometry) 1 h
      old q (advance h old q) :=
  Stage1.InfiniteDynamics.next_step h old q

theorem free (h : ℝ) (x y : Q) : Stage1.FreelyEvolves h (evolve h x y) :=
  Stage1.InfiniteDynamics.free h x y

theorem forced {h : ℝ} {q : ℕ → Q} (hq : Stage1.FreelyEvolves h q) (n : ℕ) :
    q (n+2) = advance h (q n) (q (n+1)) :=
  Stage1.InfiniteDynamics.unique_step (hq n) (native h _ _)

end LightDeflection.Dynamic
