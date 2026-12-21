import LightDeflection.EntranceClock
import LightDeflection.FlightCone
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


abbrev pitchStep (n : ℕ) := PulseSpeed.mesh n
abbrev stepAngle (n : ℕ) := Wave.phaseStep LightDeflection.Dynamic.direction (pitchStep n)
def waitSteps (n : ℕ) := ⌈2 / stepAngle n⌉₊
def duration (n : ℕ) := pitchStep n * Wave.tick * (waitSteps n : ℝ)

theorem freqPositive : 2 < Wave.freq LightDeflection.Dynamic.direction := by
  have p := Wave.freq_sq LightDeflection.Dynamic.direction
  have q : 0 ≤ Wave.freq LightDeflection.Dynamic.direction := Real.sqrt_nonneg _
  rw [show Wave.inner3 LightDeflection.Dynamic.direction LightDeflection.Dynamic.direction = 2
    by norm_num [Wave.inner3,LightDeflection.Dynamic.direction]] at p
  nlinarith

theorem stepWindow : ∀ᶠ n in atTop, 0 < n ∧ 0 < stepAngle n ∧ stepAngle n < Real.pi := by
  have f := (Wave.frequency_limit LightDeflection.Dynamic.direction).comp meshSmall
  have g := (Wave.phase_derivative LightDeflection.Dynamic.direction).continuousAt.tendsto.comp
    (meshSmall.mono_right nhdsWithin_le_nhds)
  rw [Wave.step_zero] at g
  filter_upwards [eventually_gt_atTop (0:ℕ),f.eventually (lt_mem_nhds freqPositive),
    g.eventually (gt_mem_nhds Real.pi_pos)] with n hn h w
  have t : 0 < pitchStep n * Wave.tick := by
    unfold pitchStep mesh Wave.tick ApprovedLight.step
    positivity
  change 2 < stepAngle n / (pitchStep n * Wave.tick) at h
  exact ⟨hn,lt_trans (by positivity) ((lt_div_iff₀ t).mp h),w⟩

theorem durationLimit :
    Tendsto duration atTop (𝓝 (2 / Wave.freq LightDeflection.Dynamic.direction)) := by
  have p := (Wave.frequency_limit LightDeflection.Dynamic.direction).comp meshSmall
  have g := (tendsto_const_nhds (x:=(2:ℝ))).div p
    (show Wave.freq LightDeflection.Dynamic.direction ≠ 0 by linarith [freqPositive])
  have u := g.add ((meshSmall.mono_right nhdsWithin_le_nhds).mul_const Wave.tick)
  rw [zero_mul,add_zero] at u
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' g u
  all_goals
    filter_upwards [stepWindow] with n h
    obtain ⟨hn,hp,_⟩ := h
    have t : 0 < pitchStep n * Wave.tick := by
      unfold pitchStep mesh Wave.tick ApprovedLight.step
      positivity
    have id : 2 / (stepAngle n / (pitchStep n * Wave.tick)) =
        pitchStep n * Wave.tick * (2 / stepAngle n) := by field_simp
    simp only [duration]
    first
    | exact id.trans_le (mul_le_mul_of_nonneg_left (Nat.le_ceil _) t.le)
    | exact le_trans (mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one
        (by positivity : 0 ≤ 2 / stepAngle n)).le t.le) (by rw [mul_add,mul_one,← id]; exact le_rfl)

theorem guard : ∀ᶠ n in atTop, waitSteps n ≤ 19*n := by
  filter_upwards [stepWindow,durationLimit.eventually (gt_mem_nhds
    (show 2 / Wave.freq LightDeflection.Dynamic.direction < 1 from
      (div_lt_one (by linarith [freqPositive])).mpr freqPositive))] with n hn p
  have h : 0 < (n:ℝ) := by exact_mod_cast hn.1
  change (n:ℝ)⁻¹*(1/19)*(waitSteps n:ℝ) < 1 at p
  field_simp at p
  exact_mod_cast (show (waitSteps n:ℝ) ≤ 19*(n:ℝ) by linarith)

theorem timedVacuum :
    Tendsto (fun n => Real.sqrt 2 / duration n) atTop (𝓝 (Real.sqrt 12)) := by
  have p := (tendsto_const_nhds (x:=Real.sqrt 2)).div durationLimit
    (div_ne_zero (by norm_num) (by linarith [freqPositive]))
  rw [div_div_eq_mul_div,maxwellValue] at p
  exact p

end LightDeflection.EntranceTiming
