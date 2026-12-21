import LightDeflection.CloudPeak
import LightDeflection.BodyCalibration
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

/-- Native centered acceleration with the scalar on-site term removed. -/
def residualP (q : ℕ → Q) (n : ℕ) (i : CubicSite) : C3 :=
  let y := q (n+1)
  fun k => 361*((q (n+2)).psi i k - 2*y.psi i k + (q n).psi i k) +
    ↑(density (y.chi i) + density (y.psi i)) * y.psi i k

theorem residualEquation {q : ℕ → Q} (h : Stage1.FreelyEvolves (1/19) q)
    (n : ℕ) (i : CubicSite) (k : Fin 3) :
    residualP q n i k = -(2/361:ℂ) * adj ((q (n+1)).chi i) (lap (W (q (n+1))) i) k := by
  unfold residualP
  rw [forced h n]
  simp [advance,advanceRow,kickP,c3ScaleReal,c3Add]
  ring

theorem areaPair (c p l : C3) : pairC p (adj c l) = pairC (wedge c p) l := by
  simp [pairC,adj,wedge,Fin.sum_univ_succ]
  ring

theorem scalePair (p v : C3) (k : ℂ) :
    pairC p (fun l => k * v l) = k * pairC p v := by
  simp only [pairC,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem residualPair {q : ℕ → Q} (h : Stage1.FreelyEvolves (1/19) q)
    (n : ℕ) (i : CubicSite) :
    let y := q (n+1)
    pairC (y.chi i) (residualP q n i) = 0 ∧
    pairC (y.psi i) (residualP q n i) = -(2/361:ℂ)*pairC (W y i) (lap (W y) i) := by
  intro y
  rw [funext (residualEquation h n i),scalePair,scalePair,areaPair,areaPair]
  refine ⟨?_,rfl⟩
  simp [pairC,wedge,Fin.sum_univ_succ,y,mul_comm]

def scalarRow (q : ℕ → Q) (n : ℕ) (i : CubicSite) :=
  ∃ k : ℂ, ∀ l, (q (n+2)).psi i l + (q n).psi i l = k * (q (n+1)).psi i l

theorem scalarZero {q : ℕ → Q} (h : Stage1.FreelyEvolves (1/19) q)
    {n : ℕ} {i : CubicSite} (row : scalarRow q n i)
    (mix : pairC ((q (n+1)).chi i) ((q (n+1)).psi i) ≠ 0) :
    residualP q n i = 0 := by
  obtain ⟨k,hk⟩ := row
  let y := q (n+1)
  let scale := 361*(k-2)+↑(density (y.chi i) + density (y.psi i))
  have eq : residualP q n i = fun l => scale*y.psi i l := by
    funext l
    dsimp [residualP,scale,y]
    linear_combination (361:ℂ) * hk l
  have a := (residualPair h n i).1
  rw [eq,scalePair] at a
  have z : scale = 0 := (mul_eq_zero.mp a).resolve_right mix
  rw [eq,z]
  funext l
  simp

/-- No scalar matter oscillator can support a nonzero decaying wedge
where both fields have nonzero Hermitian overlap, even with moving chi. -/
theorem forcedTurn {q : ℕ → Q} (h : Stage1.FreelyEvolves (1/19) q)
    (n : ℕ) (tail : ∀ k, Tendsto (fun i => W (q (n+1)) i k) cofinite (𝓝 0))
    {j : CubicSite} (act : W (q (n+1)) j ≠ 0) :
    let y := q (n+1)
    ∃ i, (∀ l, density (W y l) ≤ density (W y i)) ∧
      (pairC (y.psi i) (residualP q n i)).re < 0 ∧
      (scalarRow q n i → pairC (y.chi i) (y.psi i) = 0) := by
  intro y
  obtain ⟨i,a,b⟩ := wedgePeak tail act
  have neg : (pairC (y.psi i) (residualP q n i)).re < 0 := by
    rw [(residualPair h n i).2]
    simp [Complex.mul_re]
    linarith
  refine ⟨i,a,neg,?_⟩
  intro row
  by_contra mix
  rw [scalarZero h row mix] at neg
  simp [pairC] at neg

end LightDeflection.Matter
