import LightDeflection.Response
import LeanMetric.Optical

/-! Operational ruler audit: an inhabitant's ruler is half a local
round-trip clock readout. -/
noncomputable section
namespace LightDeflection
open Filter Topology LeanMetric

def chiClock (d : ℝ) := 1-d
def chiRulerSq (d : ℝ) := 1/(chiClock d)^2
def chiRadarSpeedSq (d : ℝ) := (chiClock d)^4

/-! Replacement derived cone for the inhabitant's χ-measured continuum.
The old `actionSpeedSq` below remains available as the rejected outer branch;
this is the new spatially calibrated cone that makes the local clock and
radar ruler reciprocal. -/
def chiMeasuredConeSpeedSq (d : ℝ) := (chiClock d)^4

/- A continuous inhabitant does not count lattice cells.  It uses the local
clock scale and the local round-trip signal speed. -/
def continuousRadarRulerSq (clockScale speedSq : ℝ → ℝ) (d : ℝ) :=
  clockScale d ^ 2 / speedSq d

theorem chiContinuousRadarRulerLaw (d : ℝ) :
    continuousRadarRulerSq chiClock chiMeasuredConeSpeedSq d = chiRulerSq d := by
  unfold continuousRadarRulerSq chiMeasuredConeSpeedSq chiRulerSq chiClock
  field_simp

theorem chiMeasuredConeBase : chiMeasuredConeSpeedSq 0 = 1 := by
  simp [chiMeasuredConeSpeedSq, chiClock]

theorem chiMeasuredConeResponse :
    HasDerivAt chiMeasuredConeSpeedSq (-4) 0 := by
  unfold chiMeasuredConeSpeedSq chiClock
  convert (((hasDerivAt_const (0:ℝ) (1:ℝ)).sub
    (hasDerivAt_id' (0:ℝ))).pow 4) using 1
  norm_num

theorem chiContinuousRadarRulerResponse :
    HasDerivAt (continuousRadarRulerSq chiClock chiMeasuredConeSpeedSq) 2 0 := by
  have ht : HasDerivAt chiClock (-1) 0 := by
    unfold chiClock
    convert (hasDerivAt_const (0:ℝ) (1:ℝ)).sub
      (hasDerivAt_id' (0:ℝ)) using 1
    norm_num
  have hv := chiMeasuredConeResponse
  have hv0 : chiMeasuredConeSpeedSq 0 ≠ 0 := by
    rw [chiMeasuredConeBase]
    norm_num
  have h := (ht.pow 2).div hv hv0
  change HasDerivAt (fun d => chiClock d ^ 2 / chiMeasuredConeSpeedSq d) 2 0
  convert h using 1
  norm_num [chiClock, chiMeasuredConeSpeedSq]

theorem chiRadarRuler {d : ℝ} (hd1 : d < 1) :
    continuousRadarRulerSq chiClock chiRadarSpeedSq d = chiRulerSq d := by
  have hc : 0 < chiClock d := by unfold chiClock; linarith
  unfold continuousRadarRulerSq chiRulerSq chiClock chiRadarSpeedSq
  field_simp
  simp [chiClock]

def actionSpeedSq (d : ℝ) := speedSq (X*(1-d)^2) / F

theorem actionSpeedBase : actionSpeedSq 0 = 1 := by
  have hf : F ≠ 0 := by linarith [data.1]
  unfold actionSpeedSq
  rw [show X * (1 - (0:ℝ))^2 = X by ring]
  exact div_self (by simpa [F] using hf)

set_option maxHeartbeats 1200000 in
theorem actionSpeedResponse : HasDerivAt actionSpeedSq (-2*eta) 0 := by
  have harg : HasDerivAt (fun d : ℝ => X*(1-d)^2) (-2*X) 0 := by
    have h0 := ((((hasDerivAt_id' (0:ℝ)).const_sub 1).pow 2).const_mul X)
    norm_num at h0
    simpa [mul_comm] using h0
  have hs : HasDerivAt speedSq (deriv speedSq X)
      (X*(1-(0:ℝ))^2) := by
    rw [show X*(1-(0:ℝ))^2 = X by ring]
    exact smooth.hasDerivAt
  have h := (hs.comp 0 harg).div_const F
  have hder : deriv speedSq X * (-2*X) / F = -2*eta := by
    unfold eta
    field_simp [F]
  convert h using 1
  · rfl
  · simpa [mul_comm, mul_left_comm, mul_assoc] using hder.symm

theorem actionConeNotChiRadar : ¬ HasDerivAt actionSpeedSq (-4) 0 := by
  intro h
  have ha := actionSpeedResponse.deriv
  have hb := h.deriv
  rw [hb] at ha
  have he : 0 < -2*eta := by linarith [outward]
  linarith

theorem chiRulerNeedsNewObservable : HasDerivAt chiRadarSpeedSq (-4) 0 := by
  unfold chiRadarSpeedSq chiClock
  convert (((hasDerivAt_const (0:ℝ) (1:ℝ)).sub
    (hasDerivAt_id' (0:ℝ))).pow 4) using 1
  norm_num

end LightDeflection
