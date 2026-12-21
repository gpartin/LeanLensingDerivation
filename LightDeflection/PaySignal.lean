import LightDeflection.PayVariation
import LightDeflection.PayMargin
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def averageChange (n m : ℕ) := pitchStep n * activeWork n m (76*n)

theorem changeBudget (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (r : m ≤ 2*n) :
    averageChange n m ≤ 1444 * collectedAt 76 n m := by
  have a := splitWeight 76 n m r (by omega)
  rw [powerExact r (by omega : m ≤ 76*n)] at a
  have e := mul_le_mul_of_nonneg_left (totalAllowance n m (76*n) hn hm (by omega))
    (by unfold pitchStep PulseSpeed.mesh; positivity : 0 ≤ pitchStep n)
  unfold afterAt at a
  unfold averageChange
  linarith only [e,a]

theorem mismatchesSuffice (m : ℕ → ℕ) (r : ∀ n, n ≤ m n ∧ m n ≤ 2*n)
    {b η : ℝ} (h : ∀ᶠ n in atTop, b ≤ averageChange n (m n)) (u : η < b/1444) :
    ∀ᶠ n in atTop, η ≤ afterAt 76 n (m n) := by
  have a := prefixGone 76 (by decide) m r
  filter_upwards [eventually_gt_atTop (0:ℕ),h,
    a.eventually (gt_mem_nhds (sub_pos.mpr u))] with n hn v e
  change collectedAt 76 n (m n) - afterAt 76 n (m n) < b/1444-η at e
  linarith only [e,v,changeBudget n _ hn (hn.trans_le (r n).1) (r n).2]

theorem ifLateSilent (m : ℕ → ℕ) (r : ∀ n, n ≤ m n ∧ m n ≤ 2*n)
    (h : Tendsto (fun n => afterAt 76 n (m n)) atTop (𝓝 0)) :
    Tendsto (fun n => averageChange n (m n)) atTop (𝓝 0) := by
  have a := (prefixGone 76 (by decide) m r).add h
  simp only [sub_add_cancel,add_zero] at a
  have b := a.const_mul 1444
  rw [mul_zero] at b
  apply squeeze_zero' _ _ b
  · filter_upwards with n
    exact mul_nonneg (by unfold pitchStep PulseSpeed.mesh; positivity)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact changeBudget n _ hn (hn.trans_le (r n).1) (r n).2

end LightDeflection.Receiver
