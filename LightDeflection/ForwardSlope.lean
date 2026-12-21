import LightDeflection.ForwardRows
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

def meshSlope (e : ℝ) := dt^2*(32*Real.sin e+8*Real.sin (2*e))
def meshT (e : ℝ) := dt^2*symbol e

/-- Local slope at a nonzero pitch. No extension of the phase to zero
or global choice of roots is used. -/
theorem derivativeBalance {e v : ℝ} {y : ℝ → ℝ}
    (lo : 0 < symbol e) (f : HasDerivAt y v e)
    (law : ∀ᶠ k in 𝓝 e, shell (symbol k) (-(y k))) :
    let r := mixRatio (meshT e) (y e)
    (-2*weightAt r (y e))*v = meshSlope e * stiffnessAt r := by
  intro r
  have d : HasDerivAt meshT (meshSlope e) e := by
    unfold meshT
    simp_rw [diagonal]
    have g := hasDerivAt_id' e
    convert (((g.cos.const_sub 1).const_mul 32).add
      (((g.const_mul 2).cos.const_sub 1).const_mul 4)).const_mul (dt^2) using 1
    unfold meshSlope
    ring
  have p := (derivativeRow alpha (y e)).comp e f
  have q := (derivativeRow beta (y e)).comp e f
  have z := (((p.sub (d.mul_const PulseSpeed.A)).mul (q.sub (d.mul_const PulseSpeed.B))).sub
    ((d.mul_const PulseSpeed.M).pow 2)).unique ((hasDerivAt_const e (0:ℝ)).congr_of_eventuallyEq law)
  change (-2*(alpha*circle (-y e)).im*v-meshSlope e*PulseSpeed.A)*rightRow (meshT e) (y e)+
    leftRow (meshT e) (y e)*(-2*(beta*circle (-y e)).im*v-meshSlope e*PulseSpeed.B)-
    2*(couplingAt (meshT e))^1*(meshSlope e*PulseSpeed.M)=0 at z
  have tp : 0 < meshT e := mul_pos (by norm_num [dt]) lo
  obtain ⟨ne,m,g⟩ := rows (y:=y e) tp law.self_of_nhds
  rw [m,g] at z
  apply mul_right_cancel₀ ne
  unfold r weightAt stiffnessAt
  linear_combination z

theorem velocityBound {e v : ℝ} {y : ℝ → ℝ}
    (lo : 0 < symbol e) (hi : symbol e ≤ 22)
    (a : 0 < y e) (b : y e < Real.pi)
    (f : HasDerivAt y v e) (law : ∀ᶠ k in 𝓝 e, shell (symbol k) (-(y k))) :
    |v| ≤ 4*|meshSlope e| := by
  let r := mixRatio (meshT e) (y e)
  have s := stiffnessBounds r
  have w : 0.25*(1+r^2) < -weightAt r (y e) :=
    forwardWeight lo hi a b law.self_of_nhds
  have j : 0 < -2*weightAt r (y e) := by nlinarith only [w,sq_nonneg r]
  have g : stiffnessAt r ≤ 4*(-2*weightAt r (y e)) := by linarith only [w,s.2]
  have d : (-2*weightAt r (y e))*v = meshSlope e * stiffnessAt r := derivativeBalance lo f law
  apply le_of_mul_le_mul_left _ j
  rw [← abs_of_pos j,← abs_mul,d,abs_mul,abs_of_pos (by linarith : 0 < stiffnessAt r),abs_of_pos j]
  linarith only [mul_le_mul_of_nonneg_left g (abs_nonneg (meshSlope e))]

/-- Arbitrary choice of forward branch at each resolution, with only a
local derivative at the sampled nonzero pitch. -/
theorem refinedSlope (e v : ℕ → ℝ) (y : ℕ → ℝ → ℝ)
    (pitch : Tendsto e atTop (𝓝 0))
    (localData : ∀ᶠ n in atTop, 0 < e n ∧ 0 < y n (e n) ∧ y n (e n) < Real.pi ∧
      HasDerivAt (y n) (v n) (e n) ∧
      ∀ᶠ k in 𝓝 (e n), shell (symbol k) (-(y n k))) :
    Tendsto v atTop (𝓝 0) := by
  have f : Continuous symbol := by change Continuous (fun x => symbol x); simp_rw [diagonal]; fun_prop
  have u : Continuous meshSlope := by unfold meshSlope; fun_prop
  have w : Tendsto (fun n => 4 * |meshSlope (e n)|) atTop (𝓝 0) := by
    have g := ((u.continuousAt.tendsto.comp pitch).abs.const_mul 4)
    simpa only [Function.comp_def,show meshSlope 0 = 0 by simp [meshSlope],abs_zero,mul_zero] using g
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ w
  filter_upwards [localData,pitch.eventually (gt_mem_nhds Real.pi_pos),
    (f.continuousAt.tendsto.comp pitch).eventually (gt_mem_nhds
      (show symbol 0 < 22 by simp [diagonal]))] with n hn hpi h22
  rw [Real.norm_eq_abs]
  exact velocityBound (diagonalBand hn.1 hpi).1 (le_of_lt h22)
    hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2

end LightDeflection.EntranceTiming
