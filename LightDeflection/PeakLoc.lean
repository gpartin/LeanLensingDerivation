import LightDeflection.MatchedWidth
noncomputable section
namespace LightDeflection.PulseComparison
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic hiding ratio
open LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes hiding A B
open LightDeflection.PulseSpeed
open LightDeflection.MaxwellReuse

set_option maxHeartbeats 600000
/-- The carrier phases can be arbitrary. Only a bound relative to the
low peak on any additional signal is needed. -/
def Fits (r : ℝ → ℂ) (c z a : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → abs (‖r t‖ - a*|Real.sinc ((z-c*t)/2)|) ≤ a/5

theorem peakNear {r : ℝ → ℂ} {c z a : ℝ} (fit : Fits r c z a)
    (hc : 0 < c) (hz : 0 ≤ z) (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t)
    (wins : ‖r (z/c)‖ ≤ ‖r t‖) : |z-c*t| < 4 := by
  have p := (abs_le.mp (fit (z/c) (div_nonneg hz hc.le))).1
  rw [mul_div_cancel₀ _ hc.ne',sub_self,zero_div,Real.sinc_zero,abs_one,mul_one] at p
  have u := (abs_le.mp (fit t ht)).2
  by_contra! h
  have n : (z-c*t)/2 ≠ 0 := div_ne_zero (abs_pos.mp (by linarith)) (by norm_num)
  have e : |Real.sinc ((z-c*t)/2)| ≤ 1/2 := by
    rw [Real.sinc_of_ne_zero n,abs_div]
    refine (div_le_iff₀ (abs_pos.mpr n)).mpr ?_
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [Real.abs_sin_le_one ((z-c*t)/2)]
  linarith only [p,wins,u,ha,mul_le_mul_of_nonneg_left e ha.le]

theorem measuredSpeed {z t : ℕ → ℝ} {c a : ℝ} (r : ℕ → ℝ → ℂ) (hc : 0 < c)
    (ha : 0 < a) (far : Tendsto z atTop atTop) (hz : ∀ n, 0 ≤ z n)
    (fit : ∀ n, Fits (r n) c (z n) a)
    (ht : ∀ n, 0 ≤ t n) (wins : ∀ n, ‖r n (z n/c)‖ ≤ ‖r n (t n)‖) :
    Tendsto (fun n => z n / t n) atTop (𝓝 c) := by
  have e (n) := peakNear (fit n) hc (hz n) ha (ht n) (wins n)
  have late : Tendsto t atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [far.eventually (eventually_ge_atTop (c*b+4))] with n hn
    exact le_of_mul_le_mul_left (by linarith [(abs_lt.mp (e n)).2]) hc
  have a0 : Tendsto (fun n => 4 / t n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop late
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ a0
  filter_upwards [late.eventually (eventually_gt_atTop 0)] with n p
  rw [Real.norm_eq_abs,show z n / t n - c = (z n-c*t n)/t n by field_simp,abs_div,abs_of_pos p]
  exact div_le_div_of_nonneg_right (e n).le p.le

theorem spatialScale {x y : ℝ} (l : Low x) (h : High y) (z t : ℝ) :
    lowSignal x (velocity x*z) (velocity x*t) = spatial z (velocity x) t ∧
    PulseSpeed.signal y (velocity y*z) (velocity y*t) = spatial z (velocity y) t := by
  unfold lowSignal PulseSpeed.signal spatial
  rw [← (lowSpeed l).2,← (highSpeed h).2,
    mul_inv_cancel_left₀ (lowSpeed l).1.ne',mul_inv_cancel_left₀ (highSpeed h).1.ne']
  exact ⟨rfl,rfl⟩

/-- A bounded additional waveform may change the shape and phase.
The second forward carrier is already included in the estimate. -/
theorem pairFits {x y : ℝ} (l : Low x) (h : High y) (z : ℝ)
    (L H R : ℝ → ℂ)
    (low : ∀ t, 0 ≤ t → ‖L t‖ = ‖amplitude x control 0‖*spatial z (velocity x) t)
    (high : ∀ t, 0 ≤ t → ‖H t‖ = ‖amplitude y control 0‖*spatial z (velocity y) t)
    (err : ∀ t, 0 ≤ t → ‖R t‖ ≤ ‖amplitude x control 0‖/10) :
    Fits (fun t => L t + (H t + R t)) (velocity x) z ‖amplitude x control 0‖ := by
  intro t ht
  change |‖L t + (H t + R t)‖ - ‖amplitude x control 0‖*spatial z (velocity x) t| ≤ _
  rw [← low t ht]
  have w := abs_norm_sub_norm_le (L t + (H t + R t)) (L t)
  rw [add_sub_cancel_left] at w
  apply w.trans
  apply (norm_add_le _ _).trans
  have p : spatial z (velocity y) t ≤ 1 := Real.abs_sinc_le_one _
  rw [high t ht]
  linarith only [(controlOrder h l 0).2,err t ht,
    mul_le_mul_of_nonneg_left p (norm_nonneg (amplitude y control 0))]

theorem peakExists {r : ℝ → ℂ} {c z a : ℝ} (fit : Fits r c z a)
    (hc : 0 < c) (hz : 0 ≤ z) (ha : 0 < a) (cont : Continuous r) :
    ∃ t : ℝ, 0 ≤ t ∧ |z-c*t| < 4 ∧ ∀ s : ℝ, 0 ≤ s → ‖r s‖ ≤ ‖r t‖ := by
  have mid : z/c ∈ Set.Icc 0 ((z+4)/c) :=
    ⟨div_nonneg hz hc.le,div_le_div_of_nonneg_right (by linarith) hc.le⟩
  obtain ⟨t,mem,top⟩ := isCompact_Icc.exists_isMaxOn ⟨_,mid⟩ cont.norm.continuousOn
  have m : ‖r (z/c)‖ ≤ ‖r t‖ := top mid
  refine ⟨t,mem.1,peakNear fit hc hz ha mem.1 m,?_⟩
  intro s hs
  by_cases p : s ≤ (z+4)/c
  · exact top ⟨hs,p⟩
  by_contra! bigger
  have b := (abs_lt.mp (peakNear fit hc hz ha hs (m.trans bigger.le))).1
  exact p ((le_div_iff₀ hc).mpr (by linarith))

end LightDeflection.PulseComparison
