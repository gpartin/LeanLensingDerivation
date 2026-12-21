import LightDeflection.GroupVelocity
noncomputable section
namespace LightDeflection.PulseComparison
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic hiding ratio
open LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes hiding A B
open LightDeflection.PulseSpeed
open LightDeflection.MaxwellReuse

theorem imRange (c : ℂ) (hc : unit c) (y : ℝ) :
    -1 ≤ (c*circle (-y)).im ∧ (c*circle (-y)).im ≤ 1 := by
  have w := unitParts (show unit (c*circle (-y)) by
    unfold unit; rw [star_mul,mul_assoc,← mul_assoc (star c),show star c*c = 1 from hc,one_mul]
    exact unit_circle _)
  constructor <;> nlinarith [sq_nonneg (c*circle (-y)).re]

theorem shiftReal (c : ℂ) (y : ℝ) :
    LeanMetric.shift c (-y) = 2 * (c.re - (c*circle (-y)).re) := by
  simp only [LeanMetric.shift,Complex.mul_re,circle]
  ring

theorem lowBound {x : ℝ} (h : Low x) : 0.086 < velocity x := by
  have k : a x < 0.08 := by
    have p := mul_pos (lowRatio h).1 smallCoeffs.1
    rw [ratio,neg_div,neg_mul,div_mul_cancel₀ _ smallCoeffs.1.ne'] at p
    unfold rowA at p
    linarith only [p,smallCoeffs.2.2.2.2]
  unfold a at k
  rw [shiftReal] at k
  have r : 0.88 < (alpha*circle (-x)).re := by linarith [alphaBounds.1]
  have j : -0.48 < (alpha*circle (-x)).im := by
    nlinarith only [r,unitParts (rotorUnit (-x))]
  have e : (ratio x)^2 < 0.0625 := by nlinarith [(lowRatio h).1,(lowRatio h).2]
  have l : -0.55 < speedWeight x := by
    unfold speedWeight
    linarith only [e,j,mul_le_mul_of_nonneg_left (imRange beta reference_rotors.2.1 x).1
      (sq_nonneg (ratio x))]
  rw [velocity,lt_div_iff₀ (by linarith [(smallWeight h).2])]
  linarith only [l,slopeBounds.1,mul_le_mul_of_nonneg_left (stiff x)
    (show 0 ≤ slopeK by linarith [slopeBounds.1])]

theorem highBound {y : ℝ} (h : High y) : velocity y < 0.042 := by
  have n := highRatio h
  have t : 1600 < (ratio y)^2 := by nlinarith
  have g : stiffness y < 0.68*(ratio y)^2 := by
    have u : pop0-radius0*ratio y < -15.4*ratio y := by
      have z : radius0 < 15.2 := by norm_num [radius0]
      linarith only [n,mul_lt_mul_of_neg_right z (show ratio y < 0 by linarith),
        reference_data.2.2.2.1]
    have q : 0 < pop0-radius0*ratio y := by
      linarith [reference_data.2.2.1,mul_neg_of_pos_of_neg reference_data.1
        (show ratio y < 0 by linarith)]
    rw [stiffnessForm]
    nlinarith only [t,pow_lt_pow_left₀ u q.le (by decide : (2:ℕ) ≠ 0)]
  have a : (beta*circle (-y)).im < -0.8 := by
    have p : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi (by linarith [h.1,Real.pi_pos]) h.2.1
    have q : (beta*circle (-y)).im < 0 := by
      simp only [Complex.mul_im,circle,Real.cos_neg,Real.sin_neg]
      linarith only [mul_pos (show 0 < beta.re by linarith [reference_rotors.2.2.2.2.1]) p,
        mul_neg_of_pos_of_neg reference_rotors.2.2.2.2.2.1 (show Real.cos y < 0 by linarith [highCos h])]
    have r : (beta*circle (-y)).re < 0.6 := by
      have e := h.2.2.2.1
      unfold b at e
      rw [shiftReal] at e
      linarith only [betaBounds.1,e,smallCoeffs.2.2.1]
    have e : 0 < (beta*circle (-y)).re := by
      have v := (rowIdentities h.2.2.2.2).2.1
      have d : rowB y < 0.01 := by
        by_contra! hn
        linarith only [v,smallCoeffs.2.1,mul_le_mul_of_nonneg_left hn (by linarith : 0 ≤ -ratio y),n]
      have c : t₀*PulseSpeed.B < 0.05 := by norm_num [t₀,dt,PulseSpeed.B,m22,radius0]
      unfold rowB b at d
      rw [shiftReal] at d
      linarith only [d,c,reference_rotors.2.2.2.2.1]
    have v : Complex.normSq (beta*circle (-y)) = 1 := by
      rw [map_mul,norm_unit reference_rotors.2.1,norm_unit (unit_circle _),one_mul]
    rw [Complex.normSq_apply] at v
    nlinarith only [v,e,r,q]
  have w : speedWeight y < 1-0.8*(ratio y)^2 := by
    unfold speedWeight
    linarith only [(imRange alpha reference_rotors.1 y).2,
      mul_lt_mul_of_pos_left a (show 0 < (ratio y)^2 by linarith)]
  rw [velocity,div_lt_iff₀ (by linarith [largeWeight h])]
  linarith only [w,g,t,mul_lt_mul_of_pos_right slopeBounds.2 (by linarith [stiff y] : 0 < stiffness y)]

theorem twiceAsFast {x y : ℝ} (l : Low x) (h : High y) :
    2 * (deriv pitch y)⁻¹ < (deriv lowPitch x)⁻¹ := by
  rw [(lowSpeed l).2,(highSpeed h).2]
  linarith [lowBound l,highBound h]

end LightDeflection.PulseComparison
