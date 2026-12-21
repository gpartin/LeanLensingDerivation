import LightDeflection.MassContinuity
import LightDeflection.MassInertia
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

def observable (A : Patch) (d : Prior) (s t : ℝ) :=
  let q := probe (coat A) d t s
  (inside A q 2 - 2*inside A q 1 + inside A q 0) / ((1/19)* (t^2*S))

theorem limitOnSurface (A : Patch) (ha : surrounds A) (d : Prior) :
    ∀ᶠ s : ℝ in 𝓝 0, Tendsto (observable A d s) (𝓝[≠] 0)
      (𝓝 (across A (fun i j => reading d i j s))) := by
  have h : ∀ᶠ s : ℝ in 𝓝 0, ∀ i ∈ A, ∀ k : C19Neighbor, nb i k ∉ A →
      Tendsto (fun t => flow (probe (coat A) d t s 2) i (nb i k) / (t^2*S))
        (𝓝[≠] 0) (𝓝 (reading d i (nb i k) s)) := by
    apply (eventually_all_finset A).mpr
    intro i hi
    apply eventually_all.mpr
    intro k
    by_cases e : nb i k ∈ A
    · exact Eventually.of_forall fun _ g => (g e).elim
    have ni : i ≠ 0 := fun u => e (u.symm ▸ ha.2 k)
    have nj : nb i k ≠ 0 := fun u => e (u.symm ▸ ha.1)
    obtain ⟨a,b⟩ := covers A i hi k
    exact (smallProbe d ni nj a b).mono fun _ y _ => y
  filter_upwards [h] with s hs
  have eq : observable A d s =
      fun t => across A (fun i j => flow (probe (coat A) d t s 2) i j / (t^2*S)) := by
    funext t
    dsimp only [observable]
    rw [(releaseLaw A (coat A) d s t).2,mul_div_mul_left _ _ (by norm_num : (1/19:ℝ) ≠ 0)]
    simp only [across,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    split <;> ring
  rw [eq]
  unfold across
  apply tendsto_finsetSum
  intro i hi
  apply tendsto_finsetSum
  intro k _
  by_cases e : nb i k ∈ A
  · simp only [e,ite_true]; exact tendsto_const_nhds
  · simp only [e,ite_false]; exact (hs i hi k e).const_mul _

/-- Measured enclosed matter charge only. Small-probe limit first.
No physical mass, geodesic or optical coefficient assumed. -/
def measured (A : Patch) (d : Prior) (s : ℝ) :=
  limUnder (𝓝[≠] 0) (observable A d s)

theorem calibration (A : Patch) (ha : surrounds A) (d : Prior) (m : ℝ)
    (h : measures d m) :
    HasDerivAt (measured A d) (12*m/χref) 0 := by
  apply (surfaceLaw ha h).congr_of_eventuallyEq
  filter_upwards [limitOnSurface A ha d] with s hs
  exact hs.limUnder_eq

theorem releaseTest (A : Patch) (ha : surrounds A) :
    0 < deriv (measured A tuned) 0 ∧
    deriv (measured A tuned) 0 < deriv (measured A uniform) 0 ∧
    deriv (measured A (prepare 2)) 0 = 0 ∧
    deriv (measured A (prepare 4)) 0 = - deriv (measured A uniform) 0 := by
  have x : measures tuned localScale := fun i j h k => (twoReadings i j h k).1
  have y : measures uniform fixedScale := fun i j h k => (twoReadings i j h k).2
  rw [(calibration A ha _ _ x).deriv,(calibration A ha _ _ y).deriv,
    (calibration A ha _ _ (adjustedMeasure 2)).deriv,(calibration A ha _ _ (adjustedMeasure 4)).deriv]
  obtain ⟨a,b⟩ := distinctScale
  refine ⟨by positivity,div_lt_div_of_pos_right (by linarith) (by norm_num),by ring,by ring⟩
end LightDeflection.Matter
