import LightDeflection.FrontExclusion
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology


def tipCut (j : CubicSite) (n : ℕ) := depth j + 2*(n:ℤ)

theorem tipProgress (j : CubicSite) (n : ℕ) :
    progressAt j (tipCut j) n = 2*(n:ℝ) := by
  simp [progressAt,tipCut]

theorem tipSpeed (j : CubicSite) : linearRate (progressAt j (tipCut j)) 2 := by
  apply (tendsto_const_nhds (x:=(2:ℝ))).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [tipProgress,mul_div_cancel_right₀ _ (by positivity : (n:ℝ) ≠ 0)]

variable (j : CubicSite) (s : ℝ) (cut : ℕ → ℤ)

theorem tipCap (bath : Bath (Stage2.history s)) {n : ℕ} (hn : 0 < n) :
    |heading j s (tipCut j) n| ≤ (n:ℝ)⁻¹ := by
  have near : depth j < tipCut j n := by unfold tipCut; omega
  have b := (angularCap j s (tipCut j) near).resolve_right
    (strictlyForward j bath hn near le_rfl).1.ne'
  rw [tipProgress] at b
  apply b.trans
  have h : (0:ℝ) < n := by positivity
  field_simp
  linarith

theorem depthMonotone {n : ℕ} {t u : ℤ} (near : depth j < t) (le : t ≤ u) :
    frontMoment j s u (ahead j) n ≤ frontMoment j s t (ahead j) n := by
  have inc : downstream (cloud j n) u ⊆ downstream (cloud j n) t := by
    intro i hi
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨a,le.trans b⟩
  apply Finset.sum_le_sum_of_subset_of_nonneg inc
  intro i hi _
  have h := near.trans_le (Finset.mem_filter.mp hi).2
  exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le)) (Carrier.positive _ _ _)

/-- Contribution below a faster cut. Keep the entire forward denominator. -/
def trailingShare (fast : ℕ → ℤ) (n : ℕ) :=
  (excess j s cut 0 n - excess j s fast 0 n) / beamMoment j s cut (ahead j) n

theorem omitBound (bath : Bath (Stage2.history s)) (fast : ℕ → ℤ) {n : ℕ}
    (hn : 0 < n) (lo : depth j < cut n) (mid : cut n ≤ fast n)
    (hi : fast n ≤ tipCut j n) :
    |heading j s cut n - trailingShare j s cut fast n| ≤ |heading j s fast n| := by
  have p := (strictlyForward j bath hn lo (mid.trans hi)).2
  have q := (strictlyForward j bath hn (lo.trans_le mid) hi).2
  simp only [heading,trailingShare,exactExcess,zero_mul,sub_zero,beamMoment,← sub_div,
    sub_sub_cancel,abs_div,abs_of_pos p,abs_of_pos q]
  exact div_le_div_of_nonneg_left (abs_nonneg _) q (depthMonotone j s lo mid)

theorem omitTip (bath : Bath (Stage2.history s)) {n : ℕ}
    (hn : 0 < n) (lo : depth j < cut n) (hi : cut n ≤ tipCut j n) :
    |heading j s cut n - trailingShare j s cut (tipCut j) n| ≤ (n:ℝ)⁻¹ :=
  (omitBound j s cut bath _ hn lo hi le_rfl).trans (tipCap j s bath hn)

theorem bulkEquivalent (bath : Bath (Stage2.history s)) (fast : ℕ → ℤ)
    (valid : ∀ᶠ n in atTop, depth j < cut n ∧ cut n ≤ fast n ∧ fast n ≤ tipCut j n)
    (speed : linearRate (progressAt j fast) 2) (x : ℝ) :
    Tendsto (heading j s cut) atTop (𝓝 x) ↔
      Tendsto (trailingShare j s cut fast) atTop (𝓝 x) := by
  have g := sublinearLag j s fast bath (valid.mono (fun _ h => ⟨h.1.trans_le h.2.1,h.2.2⟩)) speed
  have e : Tendsto (fun n => heading j s cut n - trailingShare j s cut fast n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Real.norm_eq_abs]
    apply squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) _ (by simpa using g.abs :
      Tendsto (fun n => |heading j s fast n|) atTop (𝓝 0))
    filter_upwards [eventually_gt_atTop (0:ℕ),valid] with n hn h
    exact omitBound j s cut bath fast hn h.1 h.2.1 h.2.2
  constructor
  · intro h
    simpa only [sub_sub_cancel,sub_zero] using h.sub e
  · intro h
    simpa only [sub_add_cancel,zero_add] using e.add h

end LightDeflection.Dynamic.Flyby.Modes
