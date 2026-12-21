import LightDeflection.MatchArrival
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

theorem matchedEnvelope (n m : ℕ) (hm : 2 ≤ m) (r : m ≤ 2*n) :
    ‖impulse n (2*m) m‖ ≤ (2/361*radius0)*(1/20:ℝ)^(m-1) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [← initialMatch _ _ r (by omega),(matchedLaunch n t r).2,Nat.succ_sub_one]
  have a : (testShot 76 n).read t t ≤ (1/20:ℝ)^t := by
    have w := (testShot 76 n).firstBand (show 0 < t by omega)
    simpa [Shot.scale,testShot,exampleLaunch] using w.2
  have e : ‖leadC (testShot 76 n) t‖ + ‖leadP (testShot 76 n) t‖ ≤ (1/20:ℝ)^t := a
  exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (norm_nonneg _)).trans e)
    (mul_nonneg (by norm_num) reference_data.1.le)

theorem matchedFades (m : ℕ → ℕ) (r : ∀ n, n ≤ m n ∧ m n ≤ 2*n) :
    Tendsto (fun n => ‖impulse n (2*m n) (m n)‖) atTop (𝓝 0) := by
  have a := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/20)
    (by norm_num : (1:ℝ)/20 < 1)
  have b : Tendsto (fun n => m n - 1) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (k+1)] with n hn
    have w := (r n).1
    omega
  have c := (a.comp b).const_mul (2/361*radius0)
  rw [mul_zero] at c
  apply squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) _ c
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  exact matchedEnvelope n _ (hn.trans (r n).1) (r n).2

end LightDeflection.Receiver
