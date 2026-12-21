import LightDeflection.SpeedGap
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
noncomputable section
namespace LightDeflection.PulseComparison
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic hiding ratio
open LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes hiding A B
open LightDeflection.PulseSpeed
open LightDeflection.MaxwellReuse

open MeasureTheory Set

/-- Unit χ intensity of the limiting equal-temporal-bandwidth pulse. -/
def profileSq (u : ℝ) := (Real.sinc (u/2))^2

theorem profileBound (u : ℝ) : profileSq u * (1+u^2) ≤ 5 := by
  have a : profileSq u ≤ 1 := by
    unfold profileSq
    nlinarith [Real.sinc_le_one (u/2),Real.neg_one_le_sinc (u/2)]
  have b : Real.sinc (u/2)*u = 2*Real.sin (u/2) := by
    by_cases h : u = 0
    · simp [h]
    rw [Real.sinc_of_ne_zero (by exact div_ne_zero h (by norm_num))]
    field_simp
  have c : profileSq u * u^2 ≤ 4 := by
    rw [profileSq,← mul_pow,b]
    nlinarith [Real.sin_sq_add_cos_sq (u/2),sq_nonneg (Real.cos (u/2))]
  linarith

theorem profileCont : Continuous profileSq :=
  (Real.continuous_sinc.comp (continuous_id.div_const 2)).pow 2

theorem profileFinite : Integrable profileSq := by
  apply (integrable_inv_one_add_sq.const_mul 5).mono' profileCont.aestronglyMeasurable
  filter_upwards with u
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ profileSq u from sq_nonneg _),← div_eq_mul_inv]
  exact (le_div_iff₀ (by positivity)).mpr (profileBound u)

def area := ∫ u : ℝ, profileSq u
def captured (d : ℝ) := ∫ t in Ici (0:ℝ), profileSq (d-t)

theorem areaPos : 0 < area :=
  integral_pos_of_integrable_nonneg_ne_zero (x:=0) profileCont profileFinite
    (fun _ => sq_nonneg _) (by simp [profileSq])

theorem delayShift (d : ℝ) : captured d = ∫ u in Iic d, profileSq u := by
  rw [captured,← integral_indicator measurableSet_Ici,← integral_indicator measurableSet_Iic]
  conv_rhs => rw [← integral_sub_left_eq_self _ volume d]
  apply integral_congr_ae
  filter_upwards with t
  simp [Set.indicator]

theorem halfArea : captured 0 = area/2 := by
  have a := integral_add_compl (measurableSet_Iic (a:=(0:ℝ))) profileFinite
  rw [compl_Iic] at a
  have b := integral_comp_neg_Ioi 0 profileSq
  have e : (fun x => profileSq (-x)) = profileSq := by
    funext x
    rw [profileSq,neg_div,Real.sinc_neg];rfl
  rw [e,neg_zero] at b
  rw [delayShift,area]
  linarith

theorem areaRange {d : ℝ} (hd : 0 ≤ d) : area/2 ≤ captured d ∧ captured d ≤ area := by
  rw [← halfArea,delayShift,delayShift]
  refine ⟨setIntegral_mono_set profileFinite.integrableOn
    (Eventually.of_forall (fun _ => sq_nonneg _)) (Eventually.of_forall (fun _ h => le_trans h hd)),
    setIntegral_le_integral profileFinite (Eventually.of_forall (fun _ => sq_nonneg _))⟩

end LightDeflection.PulseComparison
