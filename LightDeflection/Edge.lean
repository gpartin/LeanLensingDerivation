import LightDeflection.Crossing

noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology


def axial (q : Q) (i : CubicSite) :=
  q.chi i 0 = 0 ∧ q.chi i 1 = 0 ∧ q.psi i 0 = 0 ∧ q.psi i 1 = 0

theorem gravityAxial (s : ℝ) (n : ℕ) (i : CubicSite) : axial (Stage2.history s n) i := by
  simp [axial,Stage2.history,Stage2.bodyHistory,V37WeakSourceBalance.rotatingLayers,
    c3ScaleComplex,c3ScaleReal,haloDirection,basis]

theorem axialArea {q : Q} {i : CubicSite} (h : axial q i) : W q i = 0 := by
  obtain ⟨a,b,c,d⟩ := h
  funext j
  fin_cases j <;> simp [wedge,a,b,c,d]

theorem oneBond {x y : CubicSite → C3} {i : CubicSite}
    (hi : x i = y i) (hn : ∀ d, d ≠ 14 → x (nb i d) = y (nb i d)) (k : Fin 3) :
    lap x i k = lap y i k - (x (back i) k-y (back i) k) := by
  suffices h : lap x i k - lap y i k = - (x (back i) k-y (back i) k) by
    linear_combination h
  unfold lap Stage1.InfiniteDynamics.lap scalarC19Laplacian
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single (14 : C19Neighbor)]
  · simp [hi,back, nb, c19Weight, LeanDirac.c19Weight]
  · intro d _ hd
    simp only [hi,show x (infiniteGeometry.neighbor i d) = _ from hn d hd, sub_self]
  · simp

def gain : ℂ := 2*(Wave.tick:ℂ)^2

structure Arrival (q b : ℕ → Q) (n : ℕ) (i : CubicSite) : Prop where
  chi : (q (n+2)).chi i 0 =
    gain*((q (n+1)).chi (back i) 0 + star ((b (n+1)).psi i 2)*W (q (n+1)) (back i) 1 /361)
  psi : (q (n+2)).psi i 0 =
    -gain*star ((b (n+1)).chi i 2)*W (q (n+1)) (back i) 1 /361
  regulator : (q (n+2)).chi i 2 - (b (n+2)).chi i 2 =
    gain*((q (n+1)).chi (back i) 2 - (b (n+1)).chi (back i) 2)
  matter : (q (n+2)).psi i 2 = (b (n+2)).psi i 2

/-- Exact identities on the earliest diagonal, with all nonlinear
on-site terms retained until the unperturbed history is subtracted. -/
theorem incoming {a b : ℕ → Q} {cut : ℤ}
    (ha : Stage1.FreelyEvolves Wave.tick a) (hb : Stage1.FreelyEvolves Wave.tick b)
    (axis : ∀ n i, axial (b n) i) (n : ℕ) (i : CubicSite)
    (here : depth i = cut + 2 * ((n : ℤ) + 1)) :
    Arrival (cross cut a b) b n i := by
  let q := cross cut a b
  have hq : Stage1.FreelyEvolves Wave.tick q := free _ _ _
  have old : same (q n) (b n) i := by
    cases n with
    | zero =>
      have h : ¬ depth i ≤ cut := by omega
      simp [q,cross,Stage1.InfiniteDynamics.evolve,same,join,h]
    | succ n => exact (cone ha hb n i).2 (by omega)
  have now : same (q (n+1)) (b (n+1)) i := (cone ha hb n i).2 (by omega)
  have other (d : C19Neighbor) (h : d ≠ 14) :
      same (q (n+1)) (b (n+1)) (nb i d) := by
    apply (cone ha hb n _).2
    rw [stepDepth]
    have := (bounds d).2.2 h
    omega
  have eq {x y : Q} {j} (h : same x y j) : W x j = W y j := by rw [W, Stage1.InfiniteDynamics.W,W,
    Stage1.InfiniteDynamics.W,h.1,h.2]
  have dw := oneBond (eq now) (fun d h => eq (other d h)) 1
  rw [axialArea (axis _ _),Pi.zero_apply,sub_zero] at dw
  have dr := oneBond now.2 (fun d h => (other d h).2)
  have a0 := (axis (n+1) (back i)).1
  have c1 := (axis (n+1) i).2.1
  have p1 := (axis (n+1) i).2.2.2
  have c0 := (axis (n+1) i).1
  have p0 := (axis (n+1) i).2.2.1
  have eh := (axis (n+2) i).1
  have ep := (axis (n+2) i).2.2.1
  change Arrival q b n i
  constructor
  · rw [← sub_zero ((q (n+2)).chi i 0),← eh,forced hq,forced hb]
    simp [advance_formula,advanceRow_formula,kickC_formula,c3Add,c3ScaleReal,adj_formula,
      old.2,now.1,now.2,dw,dr,a0,p1,gain]
    ring
  · rw [← sub_zero ((q (n+2)).psi i 0),← ep,forced hq,forced hb]
    simp [advance_formula,advanceRow_formula,kickP_formula,c3Add,c3ScaleReal,adj_formula,
      old.1,now.1,now.2,dw,c1,gain]
    ring
  · rw [forced hq,forced hb]
    simp [advance_formula,advanceRow_formula,kickC_formula,c3Add,c3ScaleReal,adj_formula,old.2,
      now.1,now.2,
      dr,p0,p1,gain]
    ring
  · rw [forced hq,forced hb]
    simp [advance_formula,advanceRow_formula,kickP_formula,c3Add,c3ScaleReal,adj_formula,old.1,
      now.1,now.2,c0,c1]
end LightDeflection.Dynamic
