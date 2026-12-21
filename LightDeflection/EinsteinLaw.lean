import LightDeflection.Phase
import LightDeflection.Point
import LightDeflection.RulerResponse
import LightDeflection.ChiMetricAudit

/-! The inhabitant's chi-calibrated optical law. -/
noncomputable section
namespace LightDeflection
open Filter Topology LeanMetric.Rays

def chiClockScale (d : ℝ) := 1-d
def chiTimeSq (d : ℝ) := -(chiMetric ((chiClockScale d)^2)) 0 0
def chiDistanceSq (d : ℝ) := (chiMetric ((chiClockScale d)^2)) 1 1
def chiIndexSq (d : ℝ) := 1 / chiMeasuredConeSpeedSq d

theorem chiTimeSq_law (d : ℝ) : chiTimeSq d = (1-d)^2 := by
  simp [chiTimeSq, chiClockScale, chiMetric]

theorem chiDistanceSq_law (d : ℝ) : chiDistanceSq d = 1/(1-d)^2 := by
  simp [chiDistanceSq, chiClockScale, chiMetric]

theorem chiIndexSq_readout (d : ℝ) :
    chiIndexSq d = chiDistanceSq d / chiTimeSq d := by
  rw [chiDistanceSq_law, chiTimeSq_law]
  unfold chiIndexSq chiMeasuredConeSpeedSq chiClock
  field_simp

def einsteinIndexSq := chiIndexSq

theorem chiMeasuredConeIndexLaw :
    ∀ d, chiMeasuredConeSpeedSq d = 1/chiIndexSq d := by
  intro d
  simp [chiMeasuredConeSpeedSq, chiIndexSq, chiClock]

theorem chiIndexFromMeasuredCone (d : ℝ) :
    chiIndexSq d = 1/chiMeasuredConeSpeedSq d := by rfl

theorem einsteinIndexResponse : HasDerivAt einsteinIndexSq 4 0 := by
  have hbase : HasDerivAt (fun d : ℝ => 1-d) (-1) 0 := by
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id' (0 : ℝ)) using 1
    norm_num
  have hratio : HasDerivAt (fun d : ℝ => 1 / (1-d)^4) 4 0 := by
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).div (hbase.pow 4) (by norm_num) using 1
    norm_num
  have heq : einsteinIndexSq = (fun d : ℝ => 1 / (1-d)^4) := by
    funext d
    simp [einsteinIndexSq, chiIndexSq, chiMeasuredConeSpeedSq, chiClock]
  rw [heq]
  exact hratio

theorem distantEinstein {m b : ℝ} (_hb : 0 < b) :
    Tendsto (fun L => deriv (angle 2 m b L) 0) atTop (𝓝 (-4*m/b)) := by
  convert (distant (2 : ℝ) m b) using 1
  ring

theorem distantEinsteinMass {M b : ℝ} (_hM : 0 < M) (hb : 0 < b) :
    Tendsto (fun L => deriv (angle 2 (mu*M) b L) 0) atTop
      (𝓝 (-4*(mu*M)/b)) := by
  simpa using (distantEinstein (m := mu*M) hb)

end LightDeflection
