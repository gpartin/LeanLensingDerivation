import LightDeflection.FinalEquation
import LightDeflection.InhabitantReadout

/-! Einstein's local observer calibration.

An inhabitant calibrates the local spatial unit so the local clock and spatial
unit are reciprocal. This is a measurement principle, not a new field or a
detector model.
-/
noncomputable section
namespace LightDeflection
open Filter Topology

def EinsteinObserverCalibration (T D : ℝ → ℝ) : Prop :=
  T 0 = 1 ∧ D 0 = 1 ∧ ∀ᶠ d in 𝓝 (0:ℝ), T d * D d = 1

theorem chiEinsteinObserverCalibration :
    EinsteinObserverCalibration inhabitantTimeScale inhabitantDistanceScale := by
  refine ⟨by simp [inhabitantTimeScale], by simp [inhabitantDistanceScale,
    inhabitantTimeScale], ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ) < 1)] with d hd
  apply inhabitantDistanceRule
  intro h
  subst d
  simp [Metric.mem_ball] at hd

theorem observerRuleClosesIndex :
    HasDerivAt inhabitantIndexSq 4 0 :=
  inhabitantIndexResponse

theorem observerRuleClosesLensing {M b : ℝ} (hM : 0 < M) (hb : 0 < b) :
    Tendsto (fun L => deriv (angle 2 (mu*M) b L) 0) atTop
      (𝓝 (-4*(GOverCSq*M)/b)) := by
  simpa [signedDeflection, GOverCSq] using finalSignedEquation hM hb

end LightDeflection
