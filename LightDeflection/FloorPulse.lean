import LightDeflection.FloorCount
import LightDeflection.FloorDirection
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

/-- A positive scaled sum of the clipped excess forces a positive density of
residual kicks at a fixed threshold. No bound on the largest kick is needed. -/
theorem excessKicks (m : ℕ → ℕ) (r : ∀ n, n ≤ m n ∧ m n ≤ 2*n)
    {c : ℝ} (hc : 0 < c) (h : ∀ᶠ n in atTop, c ≤ extraMean n (m n)) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop,
      c/2 ≤ activeFraction n (m n) b ∧ 361/2*c ≤ workMean n (m n) := by
  let b := Real.sqrt (c/152)
  have hb : 0 < b := by unfold b; positivity
  have e : b^2 = c/152 := Real.sq_sqrt (by positivity)
  refine ⟨b,hb,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),h] with n hn v
  have hm := hn.trans_le (r n).1
  have a := extraCount n _ hn hm (r n).2 b hb
  rw [e] at a
  exact ⟨by linarith only [v,a],by linarith only [v,extraEnergy n _ hn hm]⟩

theorem excessSignal (m : ℕ → ℕ) (r : ∀ n, n ≤ m n ∧ m n ≤ 2*n)
    {c η : ℝ} (h : ∀ᶠ n in atTop, c ≤ extraMean n (m n))
    (u : η < c/4) :
    ∀ᶠ n in atTop, η ≤ afterAt 76 n (m n) := by
  have a := prefixGone 76 (by decide) m r
  filter_upwards [eventually_gt_atTop (0:ℕ),h,
    a.eventually (gt_mem_nhds (sub_pos.mpr u))] with n hn v e
  change collectedAt 76 n (m n) - afterAt 76 n (m n) < c/4-η at e
  have hm := hn.trans_le (r n).1
  linarith only [e,v,extraEnergy n _ hn hm,(meanBounds n _ hn hm (r n).2).2]

theorem excessAndFlow (m : ℕ → ℕ) (r : ∀ n, n ≤ m n ∧ m n ≤ 2*n)
    {c : ℝ} (hc : 0 < c) (h : ∀ᶠ n in atTop, c ≤ extraMean n (m n))
    (f : ∀ᶠ n in atTop, 0 < directedShare n (m n)) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop,
      c/2 ≤ activeFraction n (m n) b ∧ c/8 ≤ afterAt 76 n (m n) ∧
      passes 76 n (2*(m n)) := by
  obtain ⟨b,hb,g⟩ := excessKicks m r hc h
  refine ⟨b,hb,?_⟩
  filter_upwards [g,f,excessSignal m r h (by linarith : c/8 < c/4)] with n v u w
  exact ⟨v.1,w,sharePass _ _ u⟩

end LightDeflection.Receiver
