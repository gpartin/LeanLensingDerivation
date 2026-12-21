import LightDeflection.EmptyBand
noncomputable section
namespace LightDeflection.EmptyFar
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000

def clock (s : ℝ) (n : ℕ) (i : CubicSite) :=
  V37CycleClockLoad.clock (field s n) i

def stored (s : ℝ) (i : CubicSite) :=
  (bulk (R s i ^ 2) (P s i) + (0-K)*R s i^2/2) +
    ∑ d : C19Neighbor, c19Weight d/2*(R s (infiniteGeometry.neighbor i d)-R s i)^2

theorem readings (s : ℝ) (h : Valid s) (n : ℕ) (i : CubicSite) :
    density ((field s n).psi i) = P s i ∧
    (field s n).chi i = c3ScaleReal (R s i) haloDirection ∧
    clock s n i = R s i/19 ∧
    nativeEnergy (field s n) (field s (n+1)) i = stored s i := by
  have a := FlatClock.orbit_readings (by norm_num : (1/19:ℝ) ≠ 0) (R s) (P s)
    (fun j => (h j).2.1) (fun j => (h j).2.2) n i
  exact ⟨a.1,a.2.1,orbit_readout_at_rate 0 (by norm_num [V2.centeredPhaseRateSq]) (R s)
    (P s) (fun j => (h j).1) (fun j => (h j).2.1) (fun j => (h j).2.2) n i⟩

theorem farData (s : ℝ) (h : Valid s) (n : ℕ) :
    Tendsto (fun i => density ((field s n).psi i)) cofinite (𝓝 0) ∧
    Tendsto (R s) cofinite (𝓝 19) ∧ Tendsto (clock s n) cofinite (𝓝 1) ∧
    Tendsto (fun i => latticeRadius i * (1-clock s n i)) cofinite (𝓝 (s/(76*Real.pi))) := by
  have r : Tendsto (R s) cofinite (𝓝 19) := by
    simpa using! (tendsto_const_nhds (x:=(19:ℝ))).sub (kernel_decay.const_mul s)
  have d : Tendsto (fun i => 361*(3*(1-R s i^2/361)^5)) cofinite (𝓝 0) := by
    have a := (((tendsto_const_nhds (x:=(1:ℝ))).sub ((r.pow 2).div_const 361)).pow 5).const_mul 3
    convert a.const_mul 361 using 2
    norm_num
  refine ⟨d.congr' ?_,r,?_,?_⟩
  · have u : ∀ᶠ i : CubicSite in cofinite, i ≠ 0 := by rw [eventually_cofinite]; simp
    filter_upwards [u] with i hi
    rw [(readings s h n i).1,← outerMatter s i hi]
    ring
  · have a : Tendsto (fun i => R s i/19) cofinite (𝓝 1) := by
      simpa using r.div_const 19
    exact a.congr' (Eventually.of_forall fun i => (readings s h n i).2.2.1.symm)
  · have a := c19_slice_kernel_asymptotic.const_mul (s/19)
    rw [show s/19*(1/(4*Real.pi)) = s/(76*Real.pi) by ring] at a
    apply a.congr'
    filter_upwards with i
    rw [(readings s h n i).2.2.1,R]
    ring

end LightDeflection.EmptyFar
