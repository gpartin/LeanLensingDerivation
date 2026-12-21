import LightDeflection.BodyCloud
import LightDeflection.BodyTail
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

def straight (x : Q) := ∀ i, x.chi i 0 = 0 ∧ x.chi i 1 = 0

/-- Three consecutive longitudinal cloud layers in a populated bath
exclude a decaying, nonzero wedge on the middle layer. -/
theorem straightObstruction {q : ℕ → Q} (h : Stage1.FreelyEvolves (1/19) q) (n : ℕ)
    (prev : straight (q n)) (here : straight (q (n+1))) (next : straight (q (n+2)))
    (filled : ∀ i, (q (n+1)).psi i 2 ≠ 0)
    (tail : ∀ k, Tendsto (fun i => W (q (n+1)) i k) cofinite (𝓝 0)) :
    ∀ i, W (q (n+1)) i = 0 := by
  rw [forced h n] at next
  have kill (i : CubicSite) (z : ℂ)
      (hz : -(2/361^2:ℂ) * star ((q (n+1)).psi i 2) * z = 0) : z = 0 := by
    exact (mul_eq_zero.mp hz).resolve_left
      (mul_ne_zero (by norm_num) (by simpa using filled i))
  intro i
  funext k
  fin_cases k
  · simp [W,wedge,(here i).1,(here i).2]
  · apply noArea (tail 1) _ i
    intro j
    exact kill j _ ((cloudKick _ _ j (prev j).1 here).symm.trans (next j).1)
  · apply noArea (tail 2) _ i
    intro j
    exact kill j _ ((cloudKickOther _ _ j (prev j).2 here).symm.trans (next j).2)

theorem cloudTurns {q : ℕ → Q} (h : Stage1.FreelyEvolves (1/19) q) (n : ℕ)
    (prev : straight (q n)) (here : straight (q (n+1)))
    (filled : ∀ i, (q (n+1)).psi i 2 ≠ 0)
    (tail : ∀ k, Tendsto (fun i => W (q (n+1)) i k) cofinite (𝓝 0))
    {j : CubicSite} (cloud : (q (n+1)).chi j 2 ≠ 0)
    (core : (q (n+1)).psi j 0 ≠ 0 ∨ (q (n+1)).psi j 1 ≠ 0) :
    ¬ straight (q (n+2)) := by
  intro next
  have t := straightObstruction h n prev here next filled tail j
  rcases core with p|p
  · simpa [W,wedge,(here j).1,cloud,p] using congrFun t 1
  · simpa [W,wedge,(here j).2,cloud,p] using congrFun t 2

end LightDeflection.Matter
