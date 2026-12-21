import LightDeflection.StandardFrame
import LightDeflection.Inner
import LeanMetric.Optical

noncomputable section
namespace LightDeflection.Standard
open Filter Topology LeanEinstein LeanEinstein.Stage2 LeanMetric
open scoped LeanEinstein.Stage2

/-- The actual far clock normalizes the conditional metric ruler and
the conditional squared characteristic speed in the same units. -/
theorem distantStandard :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ n : ℕ,
    Tendsto (fun i => 1-relativeDent s n i) cofinite (𝓝 1) ∧
    Tendsto (fun i => rulerSq (relativeDent s n i)) cofinite (𝓝 1) ∧
    Tendsto (fun i => (indexSq (relativeDent s n i))⁻¹) cofinite (𝓝 1) := by
  filter_upwards [point_histories] with s h
  intro n
  have clock := (h.2 n).2.2.div_const (χref/19)
  have hr : χref/19 ≠ (0:ℝ) := by norm_num
  rw [div_self hr] at clock
  have d : Tendsto (fun i => relativeDent s n i) cofinite (𝓝 0) := by
    simpa only [sub_self] using! clock.const_sub 1
  have m := localScales.2.1.continuousAt.tendsto.comp d
  have v := localScales.2.2.continuousAt.tendsto.comp d
  rw [localScales.1] at m
  simp only [base, inv_one] at v
  exact ⟨by simpa using d.const_sub 1,m,v⟩

/-- The relative length for a round-trip standard is unique after fixing
the speed. Two distinct squared speeds cannot yield the same ruler. -/
theorem differentRulers (N v w : ℝ) (hn : N ≠ 0) (hv : 0 < v) (hw : 0 < w)
    (ne : v ≠ w) : N^2/v^2 ≠ N^2/w^2 := by
  intro h
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  have eq := mul_left_cancel₀ (pow_ne_zero 2 hn) h
  exact ne (by nlinarith)

/-- The high-frequency characteristic proof uses a shrinking native
step T*e. It cannot be instantiated with the fixed native update. -/
theorem distinctScaling (T e : ℕ → ℝ) (ht : Tendsto T atTop (𝓝 0))
    (he : Tendsto e atTop (𝓝 0)) :
    ∀ᶠ j in atTop, T j * e j ≠ 1/19 := by
  filter_upwards [(ht.mul he).eventually (gt_mem_nhds
    (by norm_num : (0:ℝ)*0 < 1/19))] with n h
  exact ne_of_lt h

end LightDeflection.Standard
