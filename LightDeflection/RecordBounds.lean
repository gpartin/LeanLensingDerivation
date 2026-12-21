import LightDeflection.PulseRules
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

theorem lateMinimum (m : ℕ → ℕ) (r : ∀ n, n ≤ m n ∧ m n ≤ 2*n)
    {b c : ℝ} (hb : 0 < b) (h : ∀ᶠ n in atTop, c ≤ activeFraction n (m n) b)
    {η : ℝ} (small : η < c*b^2/192) :
    ∀ᶠ n in atTop, η ≤ afterAt 76 n (m n) := by
  have a := (prefixGone 76 (by decide) m r).const_mul 96
  have d := (noiseGone 76 m (fun n => (r n).1)).const_mul 12
  have e := a.add d
  rw [mul_zero,mul_zero,zero_add] at e
  have gap : 0 < c*b^2-192*η := by linarith only [small]
  filter_upwards [eventually_gt_atTop (0:ℕ),h,e.eventually (gt_mem_nhds gap)] with n hn w t
  change 96*(collectedAt 76 n (m n)-afterAt 76 n (m n)) + 12*noise 76 n (m n) <
    c*b^2-192*η at t
  have le : m n ≤ 76*n := by have := r n; omega
  have l := kickLower n (m n) le b hb
  have u := (scaledPair 76 n _ (hn.trans_le (r n).1) (r n).2 le).2
  linarith only [t,l,u,mul_le_mul_of_nonneg_right w (sq_nonneg b)]

theorem speedError (n r : ℕ) (hn : 0 < n) (hr : 0 < r) {b : ℝ} (hb : b < firstGap)
    (a : adverse n ≤ b) (d : adverse r ≤ b) :
    |rawSpeed 76 n - rawSpeed 76 r| ≤ Real.sqrt 2 * meshCost n r / (firstGap - b)^2 := by
  have t (k : ℕ) (hk : 0 < k) : legTime 76 k = firstGap + lateShift k := splitTime 76 k hk
  have p : 0 < firstGap - b := sub_pos.mpr hb
  have x : firstGap - b ≤ legTime 76 n := by linarith only [(ordering n hn).1,a,t n hn]
  have y : firstGap - b ≤ legTime 76 r := by linarith only [(ordering r hr).1,d,t r hr]
  have u := p.trans_le x
  have v := p.trans_le y
  have z : |legTime 76 r - legTime 76 n| ≤ meshCost n r := by
    rw [abs_sub_comm,t n hn,t r hr,add_sub_add_left_eq_sub]
    exact meshBound n r hn hr
  rw [rawSpeed,rawSpeed,div_sub_div _ _ u.ne' v.ne',mul_comm (legTime 76 n) (Real.sqrt 2),← mul_sub,
    abs_div,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_pos (mul_pos u v)]
  rw [div_le_div_iff₀ (mul_pos u v) (pow_pos p 2)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left z (Real.sqrt_nonneg _))
    (by rw [sq]; exact mul_le_mul x y p.le u.le) (by positivity)
    (mul_nonneg (Real.sqrt_nonneg _) ((abs_nonneg _).trans z))

end LightDeflection.Receiver
