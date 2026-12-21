import LightDeflection.EncounterForce
noncomputable section
namespace LightDeflection.EmptyFar
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000

open LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes

variable (a : Launch) (e : ℝ) (A : Patch)

theorem matterCone (n : ℕ) (i : CubicSite) (h : i ∉ reach {0} n) :
    (run a e A 0 n).psi i = c3Zero ∧ (run a e A 0 (n+1)).psi i = c3Zero := by
  induction n generalizing i with
  | zero =>
    have u : i ≠ 0 := by simpa [reach] using h
    have t (j) : seedPsi 0 j i = c3Zero := by
      funext k
      simp [seedPsi,V2.clockAmplitude,centralLoad,u,c3ScaleComplex,c3Zero]
    exact ⟨t 0,t 1⟩
  | succ n ih =>
    obtain ⟨u,v⟩ := ih i (smaller h)
    have w : lap (W (run a e A 0 (n+1))) i = c3Zero := by
      funext k
      unfold lap scalarC19Laplacian
      apply Finset.sum_eq_zero
      intro d _
      have j := (ih _ (around h d)).2
      simp [W,v,j,wedge,c3Zero]
    refine ⟨v,?_⟩
    rw [run]
    funext k
    simp only [normalizedStep,u,v,w]
    fin_cases k <;> simp [adj,c3Zero]

theorem localLaw (n : ℕ) (i : CubicSite) (k : Fin 3) :
    tangent (fun s => run a e A s (n+2)) i k =
      2*tangent (fun s => run a e A s (n+1)) i k -
        tangent (fun s => run a e A s n) i k +
        (Wave.tick:ℂ)^2*impulse (fun s => run a e A s (n+1)) i k := by
  simp only [run]
  exact slopeLaw (allRegular a e A n) (allRegular a e A (n+1)) i k

theorem noLocalGain (n : ℕ) (i : CubicSite) (k : Fin 3) (h : i ∉ reach {0} n)
    (b : density ((run a e A 0 (n+1)).chi i) = 361) :
    impulse (fun s => run a e A s (n+1)) i k =
      -2 * lap (tangent (fun s => run a e A s (n+1))) i k := by
  have v := (matterCone a e A n i h).2
  simp only [impulse,wellRate,well,b,drive,v]
  fin_cases k <;> simp [density,c3Zero,adj]

end LightDeflection.EmptyFar
