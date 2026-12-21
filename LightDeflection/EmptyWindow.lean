import LightDeflection.EmptyPatch
import LightDeflection.EmptyEnergy
import LightDeflection.EmptyOptics
noncomputable section
namespace LightDeflection.EmptyFar
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000

open LightDeflection.Matter LightDeflection.Dynamic.Flyby

theorem earlier {A : Patch} {i : CubicSite} {m n : ℕ} (h : safe A n i)
    (u : m ≤ n) : safe A m i := by
  induction u with
  | refl => exact h
  | step _ ih => exact ih h.1

/-- The same finite illumination suffices for every sample and every
direction of the specified detector. Weights are independent of strength. -/
def measuredFlow (a : Launch) (e : ℝ) (D : Patch) (N : ℕ)
    (wgt : ℕ → CubicSite → C19Neighbor → ℝ) (s : ℝ) :=
  ∑ n ∈ Finset.range (N+1), ∑ i ∈ D, ∑ d : C19Neighbor,
    wgt n i d * Carrier.flow (finiteWave a e (reach D (N+2)) s) n i d

theorem windowFlat (a : Launch) (e : ℝ) (D : Patch) (N : ℕ)
    (away : ∀ i ∈ D, i ∉ reach {0} (N+2))
    (wgt : ℕ → CubicSite → C19Neighbor → ℝ) :
    HasDerivAt (measuredFlow a e D N wgt) 0 0 := by
  have t (n : ℕ) (hn : n ∈ Finset.range (N+1)) (i : CubicSite) (hi : i ∈ D)
      (d : C19Neighbor) (_ : d ∈ Finset.univ) :
      HasDerivAt (fun s => wgt n i d *
        Carrier.flow (finiteWave a e (reach D (N+2)) s) n i d) 0 0 := by
    have u : n+2 ≤ N+2 := by have := Finset.mem_range.mp hn; omega
    have h := earlier (buffer (N+2) D hi (away i hi)) u
    simpa using! (patchFlow a e _ n i h d).const_mul (wgt n i d)
  simpa [measuredFlow] using! HasDerivAt.fun_sum (u:=Finset.range (N+1)) (fun n hn =>
    HasDerivAt.fun_sum (u:=D) (fun i hi => HasDerivAt.fun_sum (t n hn i hi)))

theorem controlAndResponse (a : Launch) (e : ℝ) (D : Patch) (N : ℕ)
    (away : ∀ i ∈ D, i ∉ reach {0} (N+2)) :
    Wave.Radiation (mode a) ∧
    (∀ n ≤ N, ∀ i ∈ D, same (finiteWave a e (reach D (N+2)) 0 n) (beam a e n) i) ∧
    (∀ wgt, HasDerivWithinAt (measuredFlow a e D N wgt) 0 (Set.Ici 0) 0) ∧
    (∀ᶠ s in 𝓝[≥] (0:ℝ), Stage1.FreelyEvolves Wave.tick (field s) ∧
      ∀ n, Tendsto (fun i => latticeRadius i * (1-clock s n i)) cofinite
        (𝓝 (s/(76*Real.pi)))) := by
  refine ⟨Wave.radiation _,?_,fun wgt => (windowFlat a e D N away wgt).hasDerivWithinAt,?_⟩
  · intro n hn i hi
    exact (patchControl a e _ n i (earlier (buffer (N+2) D hi (away i hi)) (by omega))).1
  · filter_upwards [smallProfile] with s hs
    exact ⟨exactMotion s hs,fun n => (farData s hs n).2.2.2⟩

end LightDeflection.EmptyFar
