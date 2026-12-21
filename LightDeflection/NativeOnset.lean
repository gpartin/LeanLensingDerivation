import LightDeflection.TrailingBulk
import LightDeflection.ShellSlope
import LightDeflection.CombinedSlope
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology


theorem positiveGrowth {f : ℝ → ℝ} {d : ℝ} (h : HasDerivAt f d 0) (z : f 0 = 0)
    (hd : 0 < d) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, d/2*s < f s ∧ f s < 2*d*s := by
  have e := h.tendsto_slope_zero_right
  filter_upwards [e.eventually (lt_mem_nhds (show d/2 < d by linarith)),
    e.eventually (gt_mem_nhds (show d < 2*d by linarith)),self_mem_nhdsWithin] with s l r p
  change 0 < s at p
  simp only [smul_eq_mul,zero_add,z,sub_zero,← div_eq_inv_mul] at l r
  exact ⟨(lt_div_iff₀ p).mp l,(div_lt_iff₀ p).mp r⟩

variable (j : CubicSite)

theorem onsetRate (hj : 0 < lateral j) :
    0 < lateralSlope j (tipCut j) 2 := by
  have e := slopeFull j (tipCut j 2) (by unfold tipCut; omega)
  rw [lateralSlope,e.deriv]
  exact slopePositive j _ hj (by unfold tipCut; omega) (by unfold tipCut; omega)

theorem onsetGrowth (hj : 0 < lateral j) :
    let D := lateralSlope j (tipCut j) 2
    ∀ᶠ s : ℝ in 𝓝[>] 0, D/2*s < excess j s (tipCut j) 0 2 ∧
      excess j s (tipCut j) 0 2 < 2*D*s := by
  exact positiveGrowth (combinedSlope j (tipCut j) 2)
    (by simp [exactExcess,beamMoment,centerEnergy]) (onsetRate j hj)

theorem turnThenFade (hj : 0 < lateral j) :
    ∀ᶠ s : ℝ in 𝓝[>] 0,
      heading j s (tipCut j) 1 = 0 ∧ 0 < heading j s (tipCut j) 2 ∧
      (∀ n : ℕ, 0 < n → |heading j s (tipCut j) n| ≤ (n:ℝ)⁻¹) ∧
      Tendsto (heading j s (tipCut j)) atTop (𝓝 0) ∧
      ∀ b : ℝ, 0 < b → ∀ᶠ n in atTop, excess j s (tipCut j) b n < 0 := by
  have valid : ∀ᶠ n in atTop, depth j < tipCut j n ∧ tipCut j n ≤ depth j + 2*(n:ℤ) := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    unfold tipCut; omega
  have g := onsetGrowth j hj
  dsimp only at g
  filter_upwards [environment.filter_mono nhdsWithin_le_nhds,g,self_mem_nhdsWithin] with s h u p
  have pos : 0 < s := p
  have d := onsetRate j hj
  exact ⟨by simp [heading,beamMoment,straightStart],
    (signFromTransfer j s _ h.1 (by decide : 0 < (2:ℕ)) (by unfold tipCut; omega)
      le_rfl 0).mpr (lt_trans (by positivity) u.1),
    fun _ hn => tipCap j s h.1 hn,sublinearLag j s _ h.1 valid (tipSpeed j),
    fun _ b => noFrontMargin j s _ h.1 valid (tipSpeed j) b⟩

end LightDeflection.Dynamic.Flyby.Modes
