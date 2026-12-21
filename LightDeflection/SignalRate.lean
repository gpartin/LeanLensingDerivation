import LightDeflection.SignalGap

noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

open Carrier

/-- One isolated laboratory harmonic, at a site and all its neighbors.
The phase ratios are measured from the current middle layer. -/
structure HarmonicAt (q : History) (n : ℕ) (i : CubicSite) (Z : ℂ)
    (k : C19Neighbor → ℂ) : Prop where
  old : amp q n i = star Z * amp q (n+1) i
  next : amp q (n+2) i = Z * amp q (n+1) i
  nearOld : ∀ d, amp q n (nb i d) = star Z * (k d * amp q (n+1) i)
  nearNow : ∀ d, amp q (n+1) (nb i d) = k d * amp q (n+1) i
  nearNext : ∀ d, amp q (n+2) (nb i d) = Z * (k d * amp q (n+1) i)

variable {q : History} {n : ℕ} {i : CubicSite} {z : ℂ} {k : C19Neighbor → ℂ}
  {L : ℝ}

theorem timeFloor (lo : 0 < L) (hi : L ≤ 96)
    (hz : z ∈ (characteristic L).roots.toFinset)
    (h : HarmonicAt q n i (alpha*z) k) :
    25 * Complex.normSq (amp q (n+1) i) ≤ energy q n i := by
  unfold energy
  apply le_add_of_le_of_nonneg
  · rw [h.old,show ∀ x u : ℂ, u - star x * u = -(star (x-1)*u) by
      intros; rw [star_sub,star_one]; ring, Complex.normSq_neg, map_mul]
    simp only [Complex.normSq_conj,Complex.star_def]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [labStep lo hi hz]) (Complex.normSq_nonneg _)
  · apply Finset.sum_nonneg
    intro d _
    exact mul_nonneg (by unfold c19Weight; split <;> norm_num)
      (div_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (by norm_num))

theorem bondRate (lo : 0 < L) (hi : L ≤ 96)
    (hz : z ∈ (characteristic L).roots.toFinset)
    (h : HarmonicAt q n i (alpha*z) k) (d : C19Neighbor) :
    |flow q n i d / energy q n i| ≤ 4/25 * |(k d).im| := by
  have b : |(alpha*z).im| ≤ 1 := by
    have a := (labGap lo hi hz).1
    rw [Complex.normSq_apply] at a
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (alpha*z).re],
      by nlinarith [sq_nonneg (alpha*z).re]⟩
  have u : |c19Weight d| ≤ 2 := by unfold c19Weight; split <;> norm_num
  have t := timeFloor lo hi hz h
  by_cases e : energy q n i = 0
  · rw [e,div_zero,abs_zero]; positivity
  have g := (positive q n i).lt_of_ne (Ne.symm e)
  rw [abs_div,abs_of_pos g,div_le_iff₀ g,flow,h.old,h.next,h.nearOld,h.nearNow,h.nearNext,
    ← harmonic,harmonicFlux,abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_nonneg (Complex.normSq_nonneg _)]
  have f := Complex.normSq_nonneg (amp q (n+1) i)
  calc
    _ ≤ 2 * (2 * (energy q n i / 25) * 1 * |(k d).im|) := by
      gcongr
      linarith
    _ = _ := by ring

/-- The whole directional current in this polarization, normalized by
its positive time-pair energy. Any fixed linear projection is allowed. -/
def transportRate (q : History) (n : ℕ) (i : CubicSite) (w : C19Neighbor → ℝ) :=
  (∑ d, w d * flow q n i d) / energy q n i

theorem fineRate (q : ℕ → History) (n : ℕ → ℕ) (i : ℕ → CubicSite)
    (w : C19Neighbor → ℝ) (L : ℕ → ℝ) (z : ℕ → ℂ)
    (k : ℕ → C19Neighbor → ℂ)
    (modes : ∀ᶠ j in atTop, 0 < L j ∧ L j ≤ 96 ∧
      z j ∈ (characteristic (L j)).roots.toFinset ∧
      HarmonicAt (q j) (n j) (i j) (alpha*z j) (k j))
    (smooth : ∀ d, Tendsto (fun j => (k j d).im) atTop (𝓝 0)) :
    Tendsto (fun j => transportRate (q j) (n j) (i j) w) atTop (𝓝 0) := by
  suffices t : ∀ d, Tendsto (fun j => w d * (flow (q j) (n j) (i j) d /
      energy (q j) (n j) (i j))) atTop (𝓝 0) by
    simp only [transportRate,Finset.sum_div,mul_div_assoc]
    simpa using tendsto_finsetSum Finset.univ (fun d _ => t d)
  intro d
  have v : Tendsto (fun j => flow (q j) (n j) (i j) d / energy (q j) (n j) (i j))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun j => norm_nonneg _) ?_
      (show Tendsto (fun j => 4/25 * |(k j d).im|) atTop (𝓝 0) by
        simpa using ((smooth d).abs.const_mul (4/25:ℝ)))
    filter_upwards [modes] with j hj
    rw [Real.norm_eq_abs]
    exact bondRate hj.1 hj.2.1 hj.2.2.1 hj.2.2.2 d
  simpa using v.const_mul (w d)

end LightDeflection.Dynamic.Flyby.Modes
