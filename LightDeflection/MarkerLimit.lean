import LightDeflection.MarkerDrive
noncomputable section
namespace LightDeflection.Marker
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000
open LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LightDeflection.EntranceTiming
open LightDeflection.PulseSpeed LightDeflection.Receiver

def baseline := (152 * (Wave.tick * Wave.freq Dynamic.direction))^2

theorem baselinePos : 0 < baseline := by
  have h := scalePositive
  unfold incidentScale at h
  exact sq_pos_of_pos (by linarith)

theorem spinChord (n : ℕ) :
    Complex.normSq (1-spin n^2) = 4 * Real.sin (stepAngle n)^2 := by
  have h : Receiver.tone 0 = 1 := by
    apply Complex.ext <;> simp [Receiver.tone,Wave.carrier,Wave.profile,Wave.tangent,mode,exampleLaunch]
  rw [spin,pow_two,toneProduct,← h,toneDiff,zero_sub,Receiver.chord,Real.cos_neg,
    ← two_mul,Real.cos_two_mul]
  linear_combination -4*Real.sin_sq_add_cos_sq (stepAngle n)

theorem factorLimit : Tendsto (fun n => Complex.normSq (factor n)) atTop (𝓝 baseline) := by
  have a : HasDerivAt (fun e => Real.sin (Wave.phaseStep Dynamic.direction e))
      (Wave.tick * Wave.freq Dynamic.direction) 0 := by
    simpa [Wave.step_zero] using! (Wave.phase_derivative Dynamic.direction).sin
  have b := (Joint.slopeQuotient a (by simp [Wave.step_zero])).comp meshSmall
  have c := a.continuousAt.tendsto.comp (meshSmall.mono_right nhdsWithin_le_nhds)
  have r := (((b.const_mul 76).add c).const_mul 2).pow 2
  convert r.congr (fun n => show (2 * (76 * (Real.sin (stepAngle n) / pitchStep n) +
    Real.sin (stepAngle n)))^2 = Complex.normSq (factor n) by
      rw [factor,map_mul,spinChord,← Complex.ofReal_natCast,← Complex.ofReal_one,
        ← Complex.ofReal_add,Complex.normSq_ofReal]
      simp only [pitchStep,mesh,div_inv_eq_mul]
      push_cast
      ring) using 2
  simp only [baseline,Wave.step_zero,Real.sin_zero]
  ring

theorem stableScale (x y : ℕ → ℂ) (h : ∀ᶠ n in atTop, factor n * x n = y n) :
    sustained (fun n => Complex.normSq (x n)) ↔ sustained (fun n => Complex.normSq (y n)) := by
  have bp := baselinePos
  constructor
  · rintro ⟨a,ap,t⟩
    refine ⟨baseline/2*a,by positivity,?_⟩
    filter_upwards [t,h,factorLimit.eventually_const_lt (show baseline/2 < baseline by linarith)]
      with n v eq g
    rw [← eq,map_mul]
    exact mul_le_mul g.le v ap.le (Complex.normSq_nonneg _)
  · rintro ⟨a,ap,t⟩
    refine ⟨a/(2*baseline),by positivity,?_⟩
    filter_upwards [t,h,factorLimit.eventually_lt_const (show baseline < 2*baseline by linarith)]
      with n v eq g
    rw [← eq,map_mul] at v
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact v.trans (mul_le_mul_of_nonneg_right g.le (Complex.normSq_nonneg _))

theorem survivalTest (m : ℕ → ℕ) (r : ∀ n, n ≤ m n ∧ m n ≤ 2*n)
    (rev : Bool) (s : ℝ) :
    sustained (fun n => Complex.normSq (response n (m n) rev s)) ↔
    sustained (fun n => Complex.normSq (residue n (m n) rev s)) := by
  apply stableScale
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact responseLaw _ _ _ _ (hn.trans_le (r n).1)

theorem contrastTest (m : ℕ → ℕ) (r : ∀ n, n ≤ m n ∧ m n ≤ 2*n) (s : ℝ) :
    sustained (fun n => Complex.normSq (response n (m n) false s - response n (m n) true s)) ↔
    sustained (fun n => Complex.normSq (residue n (m n) false s - residue n (m n) true s)) := by
  apply stableScale
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hm := hn.trans_le (r n).1
  rw [mul_sub,responseLaw _ _ _ _ hm,responseLaw _ _ _ _ hm]

end LightDeflection.Marker
