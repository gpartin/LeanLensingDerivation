import LightDeflection.TipRadius
import LightDeflection.EndTicks
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

open LeanEinstein.Stage2
open scoped LeanEinstein.Stage2

theorem clockAtLead (n m : ℕ) (hm : 0 < m) (h : m ≤ 2*n) :
    |tickPart (testShot 76 n) m 0 - firstGap| ≤ (1/20:ℝ)^m * (36/361) := by
  let p := testShot 76 n
  have e : ‖leadC p m‖ ≤ (1/20:ℝ)^m := by
    have u := (p.firstBand hm).2
    rw [show p.scale = 1 by norm_num [Shot.scale,p,testShot,exampleLaunch],mul_one] at u
    exact (le_add_of_nonneg_right (norm_nonneg (leadP p m))).trans u
  have t : |‖tipAxis p m‖ - χref| ≤ (1/20:ℝ)^m * 35 :=
    (axisNorm p m).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num))
  have sq : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      y ≤ Real.sqrt (x^2+y^2) ∧ Real.sqrt (x^2+y^2) ≤ x+y := by
    intro x y hx hy
    constructor
    · exact (Real.le_sqrt (by positivity) (by positivity)).mpr (by linarith [sq_nonneg x])
    · exact (Real.sqrt_le_iff).mpr ⟨by positivity,by nlinarith⟩
  have u := sq ‖leadC p m‖ ‖tipAxis p m‖ (norm_nonneg _) (norm_nonneg _)
  have pos : 0 ≤ (1/20:ℝ)^m := by positivity
  rw [firstClock n m h,abs_le,firstGap,show Wave.tick = 1/19 by rfl]
  unfold p at e t u
  constructor <;> linarith only [e,u.1,u.2,(abs_le.mp t).1,(abs_le.mp t).2,pos]

theorem leadLimit (m : ℕ → ℕ) (r : ∀ n, n ≤ m n ∧ m n ≤ 2*n) :
    Tendsto (fun n => tickPart (testShot 76 n) (m n) 0) atTop (𝓝 firstGap) := by
  have u := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/20)
    (by norm_num : (1:ℝ)/20 < 1)).mul_const (36/361)
  rw [zero_mul] at u
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ u
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [Real.dist_eq]
  exact (clockAtLead n (m n) (hn.trans_le (r n).1) (r n).2).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (r n).1) (by norm_num))

end LightDeflection.Receiver
