import LightDeflection.EinsteinLaw

/-! Direct inhabitant readout rules. No detector or universe simulation is used.
The inhabitant uses chi for both readings; spatial scale is reciprocal to clock
scale. -/
noncomputable section
namespace LightDeflection

def inhabitantTimeScale (d : ℝ) := 1-d
def inhabitantDistanceScale (d : ℝ) := 1/inhabitantTimeScale d
def inhabitantTimeSq (d : ℝ) := inhabitantTimeScale d ^ 2
def inhabitantDistanceSq (d : ℝ) := inhabitantDistanceScale d ^ 2
def inhabitantIndexSq (d : ℝ) := inhabitantDistanceSq d / inhabitantTimeSq d

theorem inhabitantDistanceRule {d : ℝ} (hd : d ≠ 1) :
    inhabitantTimeScale d * inhabitantDistanceScale d = 1 := by
  have h : 1-d ≠ 0 := sub_ne_zero.mpr (Ne.symm hd)
  simp [inhabitantTimeScale, inhabitantDistanceScale, h]

theorem inhabitantDistanceResponse :
    HasDerivAt inhabitantDistanceScale 1 0 := by
  unfold inhabitantDistanceScale inhabitantTimeScale
  have h := (hasDerivAt_const (0:ℝ) (1:ℝ)).div
    ((hasDerivAt_const (0:ℝ) (1:ℝ)).sub (hasDerivAt_id' (0:ℝ)))
    (by norm_num)
  convert h using 1
  norm_num

theorem inhabitantIndexResponse :
    HasDerivAt inhabitantIndexSq 4 0 := by
  unfold inhabitantIndexSq inhabitantDistanceSq inhabitantTimeSq
  have ht : HasDerivAt inhabitantTimeScale (-1) 0 := by
    unfold inhabitantTimeScale
    convert (hasDerivAt_const (0:ℝ) (1:ℝ)).sub (hasDerivAt_id' (0:ℝ)) using 1
    norm_num
  have hd : HasDerivAt inhabitantDistanceScale 1 0 :=
    inhabitantDistanceResponse
  have h := (hd.pow 2).div (ht.pow 2) (by simp [inhabitantTimeScale])
  convert h using 1
  norm_num [inhabitantTimeScale, inhabitantDistanceScale]

theorem inhabitantReadoutIsEinstein :
    inhabitantIndexSq = einsteinIndexSq := by
  funext d
  rw [einsteinIndexSq, chiIndexSq_readout, chiDistanceSq_law, chiTimeSq_law]
  simp [inhabitantIndexSq, inhabitantDistanceSq, inhabitantTimeSq,
    inhabitantDistanceScale, inhabitantTimeScale]

end LightDeflection
