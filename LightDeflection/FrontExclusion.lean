import LightDeflection.GlobalDecision
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology


variable (j : CubicSite) (s : ℝ) (cut : ℕ → ℤ)

def progressAt (n : ℕ) := (cut n : ℝ) - depth j

theorem angularCap {n : ℕ} (near : depth j < cut n) :
    |heading j s cut n| ≤ (2*((n:ℝ)+1) - progressAt j cut n) / progressAt j cut n
      ∨ frontEnergy j s (cut n) n = 0 := by
  let p := progressAt j cut n
  let X := beamMoment j s cut (ahead j) n
  let Y := beamMoment j s cut (inwardAxis j) n
  let E := frontEnergy j s (cut n) n
  by_cases e : E = 0
  · exact Or.inr e
  left
  have pe : 0 < E := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => Carrier.positive _ _ _) (Ne.symm e)
  have pp : 0 < p := sub_pos.mpr (by exact_mod_cast near)
  have cap : |Y| + X ≤ 2*((n:ℝ)+1)*E := capInward j s _ n
  have low : p*E ≤ X := frontDepth j s _ n
  have px := lt_of_lt_of_le (mul_pos pp pe) low
  change |Y/X| ≤ _ / p
  rw [abs_div,abs_of_pos px,div_le_div_iff₀ px pp]
  linarith only [mul_le_mul_of_nonneg_right cap pp.le,
    mul_le_mul_of_nonneg_left low (show 0 ≤ 2*((n:ℝ)+1) by positivity)]

theorem sublinearLag (bath : Bath (Stage2.history s))
    (valid : ∀ᶠ n in atTop, depth j < cut n ∧ cut n ≤ depth j + 2*(n:ℤ))
    (speed : linearRate (progressAt j cut) 2) :
    Tendsto (heading j s cut) atTop (𝓝 0) := by
  have u : Tendsto (fun n : ℕ => 2 * (1 + (n:ℝ)⁻¹)) atTop (𝓝 2) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).add
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).const_mul (2:ℝ)
  unfold linearRate at speed
  have h := (u.sub speed).div speed (by norm_num : (2:ℝ) ≠ 0)
  rw [sub_self,zero_div] at h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [Real.norm_eq_abs]
  apply squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) _ h
  filter_upwards [valid,eventually_gt_atTop (0:ℕ)] with n v hn
  have b := (angularCap j s cut v.1).resolve_right (strictlyForward j bath hn v.1 v.2).1.ne'
  have ne : (n:ℝ) ≠ 0 := by positivity
  simp only [Pi.div_apply]
  rw [show 2 * (1 + (n:ℝ)⁻¹) = 2*((n:ℝ)+1)/n by field_simp,
    ← sub_div,div_div_div_cancel_right₀ ne]
  exact b

theorem noFrontMargin (bath : Bath (Stage2.history s))
    (valid : ∀ᶠ n in atTop, depth j < cut n ∧ cut n ≤ depth j + 2*(n:ℤ))
    (speed : linearRate (progressAt j cut) 2) {b : ℝ} (pos : 0 < b) :
    ∀ᶠ n in atTop, excess j s cut b n < 0 := by
  filter_upwards [valid,eventually_gt_atTop (0:ℕ),
    (sublinearLag j s cut bath valid speed).eventually (gt_mem_nhds pos)] with n g hn h
  have px : 0 < beamMoment j s cut (ahead j) n := (strictlyForward j bath hn g.1 g.2).2
  rw [exactExcess,sub_neg]
  exact (div_lt_iff₀ px).mp h

end LightDeflection.Dynamic.Flyby.Modes
