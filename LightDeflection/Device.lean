import LightDeflection.RulerResponse

/-! The measuring device is made from the existing degrees of freedom.

It is an idealized two-endpoint radar device: each endpoint uses the local
clock already supplied by the C19 construction, and the signal uses the
action-derived outer cone. No new matter or new field is introduced.
-/
noncomputable section
namespace LightDeflection
open LeanMetric LeanMetric.Interval LeanMetric.Ranging

def actionDeviceRulerSq (d : ℝ) :=
  (1-d)^2 * F / speedSq (X*(1-d)^2)

theorem actionDeviceIsContinuousRadar (d : ℝ) :
    actionDeviceRulerSq d =
      continuousRadarRulerSq chiClock actionSpeedSq d := by
  have hf : speedSq X ≠ 0 := by
    have hF : 0 < F := by linarith [data.1]
    exact (ne_of_gt (by simpa [F] using hF))
  unfold actionDeviceRulerSq continuousRadarRulerSq actionSpeedSq chiClock
  field_simp [F, hf]

theorem actionDeviceRulerBase : actionDeviceRulerSq 0 = 1 := by
  have hf : speedSq X ≠ 0 := by
    have hF : 0 < F := by linarith [data.1]
    exact ne_of_gt (by simpa [F] using hF)
  unfold actionDeviceRulerSq
  rw [show (1-(0:ℝ))^2 = 1 by norm_num]
  simp [F, hf]

/- This is the ruler response of the same action-derived radar device. -/
theorem actionDeviceRulerResponse :
    HasDerivAt actionDeviceRulerSq (2*(eta-1)) 0 := by
  have hf : 0 < speedSq X := by
    have hF : 0 < F := by linarith [data.1]
    simpa [F] using hF
  have h := Ranging.metric (x:=X) (f:=speedSq) hf smooth.hasDerivAt
  change HasDerivAt (fun d => (1-d)^2 * F /
    speedSq (X*(1-d)^2)) (2*(eta-1)) 0
  simpa [F, eta, mul_assoc] using h

/- Einstein's reciprocal ruler would have derivative +2. The actual device
   made from the current action has derivative strictly below -2. -/
theorem actionDeviceNotReciprocal :
    ¬ HasDerivAt actionDeviceRulerSq 2 0 := by
  intro h
  have ha := actionDeviceRulerResponse.deriv
  have hb := h.deriv
  rw [hb] at ha
  have he : eta < 0 := outward
  linarith

/-! The complete same-action observer test.

The light signal and the ruler are both taken from the existing action.  The
observer's index is the reciprocal of the action-derived cone speed.  Thus
this theorem tests the whole proposed measuring device, rather than adding a
separate detector or counting lattice cells.
-/
def actionObserverIndexSq (d : ℝ) := 1 / actionSpeedSq d

theorem actionObserverIndexResponse :
    HasDerivAt actionObserverIndexSq (2*eta) 0 := by
  have h := (hasDerivAt_const (0:ℝ) (1:ℝ)).div actionSpeedResponse
    (by rw [actionSpeedBase]; norm_num)
  change HasDerivAt (fun d => 1 / actionSpeedSq d) (2*eta) 0
  convert h using 1
  · norm_num [actionSpeedBase]

theorem actionObserverIndexNotEinstein :
    ¬ HasDerivAt actionObserverIndexSq 4 0 := by
  intro h
  have ha := actionObserverIndexResponse.deriv
  have hb := h.deriv
  rw [hb] at ha
  have he : eta < 0 := outward
  linarith

theorem unchangedActionObserverNoGo :
    ¬ (HasDerivAt actionDeviceRulerSq 2 0 ∧
      HasDerivAt actionObserverIndexSq 4 0) := by
  intro h
  exact actionObserverIndexNotEinstein h.2

end LightDeflection
