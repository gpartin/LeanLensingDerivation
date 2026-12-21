import LightDeflection.WholePulse
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
noncomputable section
namespace LightDeflection.PulseComparison
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic hiding ratio
open LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes hiding A B
open LightDeflection.PulseSpeed
open LightDeflection.MaxwellReuse

open MeasureTheory Set

theorem highFloor {y : ℝ} (h : High y) : 0.029 < velocity y := by
  have n := highRatio h
  have t : 1600 < (ratio y)^2 := by nlinarith
  have p : 0.63*(ratio y)^2 < stiffness y := by
    have b : 0.63 < PulseSpeed.B := by norm_num [PulseSpeed.B,m22,radius0]
    unfold stiffness
    linarith only [mul_lt_mul_of_pos_right b (show 0 < (ratio y)^2 by linarith),
      mul_neg_of_pos_of_neg coeff.2.2.2 (show ratio y < 0 by linarith),coeff.2.2.1]
  have w : -1-(ratio y)^2 ≤ speedWeight y := by
    unfold speedWeight
    linarith only [(imRange alpha reference_rotors.1 y).1,
      mul_le_mul_of_nonneg_left (imRange beta reference_rotors.2.1 y).1 (sq_nonneg (ratio y))]
  rw [velocity,lt_div_iff₀ (by linarith [largeWeight h])]
  linarith only [w,t,p,mul_lt_mul_of_pos_right slopeBounds.1 (by linarith [stiff y] : 0 < stiffness y)]

theorem lowCeiling {x : ℝ} (l : Low x) : velocity x < 0.2 := by
  obtain ⟨r,u,p,v,_⟩ := reference_data
  have g : stiffness x < 1.18 := by
    have e := mul_pos r (lowRatio l).1
    have a := mul_lt_mul u (lowRatio l).2.le (lowRatio l).1 (show 0 ≤ (16:ℝ) by norm_num)
    have b : -8 < pop0-radius0*ratio x := by linarith
    have c : pop0-radius0*ratio x < 8 := by linarith
    rw [stiffnessForm]
    nlinarith only [mul_pos (sub_pos.mpr b) (sub_pos.mpr c)]
  have e : (ratio x)^2 < 0.0625 := by nlinarith [(lowRatio l).1,(lowRatio l).2]
  have w : speedWeight x < -0.297 := by
    unfold speedWeight
    linarith only [e,lowIm l,mul_le_mul_of_nonneg_left (imRange beta reference_rotors.2.1 x).2
      (sq_nonneg (ratio x))]
  rw [velocity,div_lt_iff₀ (by linarith)]
  linarith only [w,g,mul_lt_mul_of_pos_right slopeBounds.2 (by linarith [stiff x] : 0 < stiffness x)]

theorem speedRange {x y : ℝ} (l : Low x) (h : High y) :
    2*velocity y < velocity x ∧ velocity x < 7*velocity y := by
  have g := twiceAsFast l h
  rw [(lowSpeed l).2,(highSpeed h).2] at g
  exact ⟨g,by linarith [highFloor h,lowCeiling l]⟩

def spatial (z c t : ℝ) := |Real.sinc ((z-c*t)/2)|

theorem spatialArea {c : ℝ} (hc : 0 < c) (z : ℝ) (w : ℝ) :
    (∫ t in Ici (0:ℝ), w*(spatial z c t)^2) = w*captured z / c := by
  simp only [spatial,sq_abs,integral_const_mul,integral_Ici_eq_integral_Ioi]
  have a := integral_comp_mul_left_Ioi (fun u => profileSq (z-u)) 0 hc
  rw [mul_zero,smul_eq_mul] at a
  change w * (∫ t in Ioi (0:ℝ), profileSq (z-c*t)) = _
  rw [a,captured,integral_Ici_eq_integral_Ioi]
  ring

theorem widthDominance {x y : ℝ} (l : Low x) (h : High y)
    {p q b z : ℝ} (hz : 0 ≤ z) (hp : 0 < p) (hb : 0 < b) (gap : 7*b*p < q) :
    b * (∫ t in Ici (0:ℝ), p*(spatial z (velocity y) t)^2) <
      ∫ t in Ici (0:ℝ), q*(spatial z (velocity x) t)^2 := by
  have a : 0 < velocity y := by linarith [highFloor h]
  have c : 0 < velocity x := by linarith [lowBound l]
  have v := (speedRange l h).2
  have u := lt_of_lt_of_le (half_pos areaPos) (areaRange hz).1
  rw [spatialArea a,spatialArea c,← mul_div_assoc,div_lt_div_iff₀ a c]
  linarith only [mul_lt_mul_of_pos_left v (show 0 < b*p*captured z by positivity),
    mul_lt_mul_of_pos_right gap (show 0 < captured z*velocity y by positivity)]

attribute [local irreducible] link amplitude MaxwellReuse.control velocity
/-- Same spatial envelope at launch, separate branch readouts. -/
theorem matchedPair {x y : ℝ} (l : Low x) (h : High y)
    {d : ℤ} (lo : 1 ≤ d) (hi : d ≤ 2) {z : ℝ} (hz : 0 ≤ z) :
    let u := amplitude y control 0
    let v := amplitude x control 0
    14 * intensity (spatial z (velocity y)) u < intensity (spatial z (velocity x)) v ∧
    5 * (∫ t in Ici (0:ℝ), link (-y) d u*(spatial z (velocity y) t)^2) <
      ∫ t in Ici (0:ℝ), link (-x) d v*(spatial z (velocity x) t)^2 := by
  intro u v
  obtain ⟨p,q⟩ := linkGap l h lo hi
  obtain ⟨r,t⟩ := controlOrder h l 0
  change 0 < ‖u‖ at r
  change 10*‖u‖ < ‖v‖ at t
  simp only [intensity,mul_pow]
  refine ⟨widthDominance l h hz (sq_pos_of_pos r) (by norm_num) ?_,
    widthDominance l h hz p (by norm_num) (by linarith only [p,q])⟩
  nlinarith only [pow_lt_pow_left₀ t (by positivity) (by decide : (2:ℕ) ≠ 0),sq_pos_of_pos r]

end LightDeflection.PulseComparison
