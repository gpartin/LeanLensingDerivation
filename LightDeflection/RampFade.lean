import LightDeflection.RampCancel
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def channelVariation (n m : ℕ) :=
  pitchStep n * variation 1 (channel (testShot 76 n) m) m (76*n)

theorem smallRamp (n m : ℕ) (hn : 0 < n) (hm : n ≤ m) (le : m ≤ 2*n) :
    |pitchStep n * ramp (testShot 76 n) m (76*n)| ≤
      channelVariation n m / 0.36 + 76 * (1/20:ℝ)^n := by
  have s : 0 ≤ pitchStep n := by unfold pitchStep PulseSpeed.mesh; positivity
  rw [abs_mul,abs_of_nonneg s]
  have t := rampBound (testShot 76 n) (hn.trans_le hm) (by omega : m ≤ 76*n)
  rw [show (testShot 76 n).scale = 1 by norm_num [Shot.scale,testShot,exampleLaunch],mul_one] at t
  apply (mul_le_mul_of_nonneg_left t s).trans
  rw [mul_add,← mul_div_assoc,← mul_assoc (pitchStep n) (((76*n-m:ℕ):ℝ))]
  have e := mul_le_mul_of_nonneg_left
    (show ((76*n-m:ℕ):ℝ) ≤ ((76*n:ℕ):ℝ) by exact_mod_cast Nat.sub_le _ _) s
  rw [Nat.cast_mul,mul_left_comm,(scaledInterval 76 n hn).1,mul_one,Nat.cast_ofNat] at e
  exact add_le_add le_rfl (mul_le_mul e (pow_le_pow_of_le_one
    (by norm_num) (by norm_num) hm) (by positivity) (by norm_num))

theorem rampVanishes (m : ℕ → ℕ) (r : ∀ n, n ≤ m n ∧ m n ≤ 2*n)
    (smooth : Tendsto (fun n => channelVariation n (m n)) atTop (𝓝 0)) :
    Tendsto (fun n => |pitchStep n * ramp (testShot 76 n) (m n) (76*n)|) atTop (𝓝 0) := by
  have g := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/20)
    (by norm_num : (1:ℝ)/20 < 1)
  have h := (smooth.div_const (0.36:ℝ)).add (g.const_mul 76)
  rw [zero_div,mul_zero,add_zero] at h
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ h
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact smallRamp n _ hn (r n).1 (r n).2

end LightDeflection.Receiver
