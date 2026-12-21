import LightDeflection.ForcePair
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

def noise (D n m : ℕ) :=
  pitchStep n * errors (testShot D n) m (D*n)

theorem noiseGone (D : ℕ) (m : ℕ → ℕ) (h : ∀ n, n ≤ m n) :
    Tendsto (fun n => noise D n (m n)) atTop (𝓝 0) := by
  have g := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/20)
    (by norm_num : (1:ℝ)/20 < 1)
  have u := ((g.const_mul 2).pow 2).const_mul (D:ℝ)
  simp only [mul_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at u
  apply squeeze_zero' _ _ u
  all_goals
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have s : 0 ≤ pitchStep n := by unfold pitchStep PulseSpeed.mesh; positivity
    have t : (testShot D n).scale = 1 := by norm_num [Shot.scale,testShot,exampleLaunch]
    rw [noise,errors,seedError,t,mul_one,← mul_assoc]
  · positivity
  · have a : pitchStep n * (((D*n-m n:ℕ):ℝ)) ≤ (D:ℝ) := by
      have b : ((D*n-m n:ℕ):ℝ) ≤ ((D*n:ℕ):ℝ) := by exact_mod_cast Nat.sub_le _ _
      have k := mul_le_mul_of_nonneg_left b s
      rw [Nat.cast_mul,mul_left_comm,(scaledInterval D n hn).1,mul_one] at k
      exact k
    exact mul_le_mul a (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (h n)) (by norm_num)) _) (by positivity)
      (by positivity)

end LightDeflection.Receiver
