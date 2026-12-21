import LightDeflection.BudgetLine
noncomputable section
namespace LightDeflection.Receiver
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000
open LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LightDeflection.EntranceTiming
open LightDeflection.PulseSpeed

def clean (n : ℕ) := beam exampleLaunch (pitchStep n)

theorem upstream (n k : ℕ) (i : CubicSite) (h : depth i + 2*(k:ℤ) ≤ 0) :
    same (planeHistory n k) (clean n k) i ∧ same (planeHistory n (k+1)) (clean n (k+1)) i := by
  induction k generalizing i with
  | zero =>
    have u (m : ℕ) (hm : m = 0 ∨ m = 1) : same (planeHistory n m) (clean n m) i := by
      have e : lineRun n m = slabInput n m := by rcases hm with rfl|rfl <;> rfl
      have v : depth i ≤ 0 := by omega
      have w : (clean n m).chi i = Wave.carrier (mode exampleLaunch)
          (pitchStep n * (depth i:ℝ) - m*stepAngle n) := by
        change Wave.carrier (mode exampleLaunch) (waveAngle (pitchStep n) m i) = _
        congr 1
        simp [waveAngle,stepAngle,LeanDirac.latticePhase,Fin.sum_univ_three,Wave.scale,
          Dynamic.direction,depth,mul_add]
      constructor
      · simp only [planeHistory,e,spread,Function.comp_apply,slabInput,ite_eq_left v]
        rfl
      · simp only [planeHistory,e,spread,Function.comp_apply,slabInput,ite_eq_left v,w]
    exact ⟨u 0 (.inl rfl),u 1 (.inr rfl)⟩
  | succ k ih =>
    obtain ⟨u,v⟩ := ih i (by omega)
    refine ⟨v,?_⟩
    have f : Stage1.FreelyEvolves Wave.tick (clean n) := Wave.native_wave _ _
    rw [forced (planeFree n) k,forced f k]
    apply locality _ u v
    intro d
    apply (ih (nb i d) ?_).2
    rw [stepDepth]
    have t : ∀ d : C19Neighbor, c19Coord 1 d + c19Coord 2 d ≤ 2 := by decide
    have := t d
    omega

end LightDeflection.Receiver
