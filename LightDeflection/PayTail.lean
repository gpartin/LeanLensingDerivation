import LightDeflection.PayStation
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

/-- All updates starting with layer m+1, after the first received sample. -/
def tailBalance (n z m N : ℕ) :=
  ∑ k ∈ Finset.Ico m N, (springPay n k z + siteWork n k z)

theorem signedInterval (n z m N : ℕ) (h : m ≤ N) :
    tailBalance n z m N = motionAt n z N - motionAt n z m := by
  simp_rw [tailBalance,← paidStep,Finset.sum_Ico_sub _ h]

def contactAllowance (m : ℕ) : ℝ := 361/2 * ((1/20:ℝ)^m)^2

theorem tailLoss (n m N : ℕ) (hn : 0 < n) (hm : 0 < m) (r : m ≤ 2*n) (h : m ≤ N) :
    - contactAllowance m ≤ tailBalance n (2*m) m N := by
  rw [signedInterval _ _ _ _ h,firstMotion n m hn hm]
  unfold contactAllowance
  linarith only [motionPos n (2*m) N,firstSmall n m hm r]

theorem vanishingLoss (m : ℕ → ℕ) (r : ∀ n, n ≤ m n ∧ m n ≤ 2*n)
    (N : ℕ → ℕ) (h : ∀ n, m n ≤ N n) :
    Tendsto (fun n => max 0 (-tailBalance n (2*m n) (m n) (N n))) atTop (𝓝 0) := by
  have a := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/20)
    (by norm_num : (1:ℝ)/20 < 1)
  have b : Tendsto m atTop atTop := tendsto_atTop_mono (fun n => (r n).1) tendsto_id
  have c := ((a.comp b).pow 2).const_mul (361/2)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at c
  apply squeeze_zero' (Eventually.of_forall fun n => le_max_left ..) _ c
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  apply max_le (by change 0 ≤ contactAllowance (m n); unfold contactAllowance; positivity)
  exact neg_le.mp (tailLoss n (m n) (N n) hn (hn.trans_le (r n).1) (r n).2 (h n))

end LightDeflection.Receiver
