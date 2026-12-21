import LightDeflection.TimingLimit
import LightDeflection.ForwardSlope
noncomputable section
namespace LightDeflection.EntranceTiming
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic hiding ratio
open LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes hiding A B
open LightDeflection.PulseSpeed
open LightDeflection.MaxwellReuse
open LightDeflection.PulseComparison
set_option maxHeartbeats 700000

open LeanEinstein.Stage2
open scoped LeanEinstein.Stage2

def tickRate (q : History) (n : ℕ) (i : CubicSite) :=
  V37CycleClockLoad.clock (q n) i

theorem launchClock (a : Launch) (e : ℝ) (F : Patch) (c : ℤ) (s : ℝ)
    (n : ℕ) (i : CubicSite) (cover : reach (tandem i) n ⊆ F)
    (left : ∀ j ∈ reach (tandem i) n, depth j ≤ c) :
    tickRate (packet a e F c s) n i = 1 ∧
    tickRate (packet a e F c s) (n+1) i = 1 := by
  obtain ⟨p,q⟩ := patchMatch a e F c s n _ cover left i (by simp [tandem])
  have r (k : ℕ) (h : same (packet a e F c s k) (beam a e k) i) :
      tickRate (packet a e F c s) k i = 1 := by
    change Real.sqrt (density ((packet a e F c s k).chi i))/19 = 1
    rw [h.2]
    change Real.sqrt (density (Wave.carrier (mode a) (waveAngle e k i)))/19 = 1
    rw [Wave.carrier_density,show (361:ℝ) = 19^2 by norm_num,Real.sqrt_sq (by norm_num)]
    norm_num
  exact ⟨r _ p,r _ q⟩

/-- The local clock seen by a receiver before arrival, including the
populated source-free case. -/
theorem beforeArrival (a : Launch) (e : ℝ) (F : Patch) (c : ℤ) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ n : ℕ, ∀ i : CubicSite, c+2*(n:ℤ) < depth i →
      tickRate (packet a e F c s) (n+1) i = rad s i / 19 := by
  filter_upwards [point_histories] with s h
  intro n i hi
  have g := (cone (cut:=c) (show Stage1.FreelyEvolves Wave.tick (source a e F) from free _ _ _)
    h.1 n i).2 hi
  change Real.sqrt (density ((cross c (source a e F) (history s) (n+1)).chi i))/19 = _
  rw [g.2]
  exact (h.2 (n+1)).2.1 i

theorem controlClock (a : Launch) (e : ℝ) (F : Patch) (c : ℤ) (n : ℕ)
    (i : CubicSite) (hi : c+2*(n:ℤ) < depth i) :
    tickRate (packet a e F c 0) (n+1) i = χref / 19 := by
  rw [(beforeArrival a e F c).self_of_nhds n i hi]
  simp [rad,radius]

theorem convertedSlope (e v scale : ℕ → ℝ) (y : ℕ → ℝ → ℝ)
    (pitch : Tendsto e atTop (𝓝 0))
    (localData : ∀ᶠ n in atTop, 0 < e n ∧ 0 < y n (e n) ∧ y n (e n) < Real.pi ∧
      HasDerivAt (y n) (v n) (e n) ∧
      ∀ᶠ k in 𝓝 (e n), shell (symbol k) (-(y n k)))
    {a : ℝ} (units : Tendsto scale atTop (𝓝 a)) :
    Tendsto (fun n => scale n * v n / (χref / 19)) atTop (𝓝 0) := by
  simpa using (units.mul (refinedSlope e v y pitch localData)).div_const (χref / 19)

end LightDeflection.EntranceTiming
