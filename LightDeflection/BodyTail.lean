import LightDeflection.MassCalibration
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

/-- A decaying harmonic scalar cannot have a positive peak.
Choose the rightmost maximizer so one neighbor must be strictly lower. -/
theorem noPeak {f : CubicSite → ℝ} (tail : Tendsto f cofinite (𝓝 0))
    (eq : ∀ i, ∑ d, c19Weight d * (f i - f (nb i d)) = 0)
    (j : CubicSite) : f j ≤ 0 := by
  by_contra! pos
  have small : Set.Finite {k | f j ≤ f k} := by
    exact (eventually_cofinite.mp (tail.eventually (gt_mem_nhds pos))).subset
      fun k hk => not_lt.mpr hk
  obtain ⟨k,hk,top⟩ := small.toFinset.exists_max_image f
    ⟨j,small.mem_toFinset.mpr (show f j ≤ f j from le_rfl)⟩
  have high : ∀ l, f l ≤ f k := by
    intro l
    by_cases hl : f j ≤ f l
    · exact top l (small.mem_toFinset.mpr hl)
    · exact (le_of_not_ge hl).trans (small.mem_toFinset.mp hk)
  have bound : f j ≤ f k := small.mem_toFinset.mp hk
  have peaks : Set.Finite {l | f k ≤ f l} :=
    small.subset (fun l hl => le_trans bound hl)
  obtain ⟨i,hi,right⟩ := peaks.toFinset.exists_max_image (fun l => l 0)
    ⟨k,peaks.mem_toFinset.mpr (show f k ≤ f k from le_rfl)⟩
  have ki : f k ≤ f i := peaks.mem_toFinset.mp hi
  have w (d : C19Neighbor) : 0 < c19Weight d := by
    unfold c19Weight; split <;> norm_num
  have same := (Finset.sum_eq_zero_iff_of_nonneg (fun d _ =>
    mul_nonneg (w d).le (sub_nonneg.mpr ((high (nb i d)).trans
      ki)))).mp (eq i) 0 (Finset.mem_univ _)
  have e := sub_eq_zero.mp ((mul_eq_zero.mp same).resolve_left (w 0).ne')
  have t := right (nb i 0) (peaks.mem_toFinset.mpr
    (le_trans ki e.le))
  norm_num [stepAt,c19Coord] at t

theorem noTail {f : CubicSite → ℝ} (tail : Tendsto f cofinite (𝓝 0))
    (eq : ∀ i, ∑ d, c19Weight d * (f i - f (nb i d)) = 0)
    (j : CubicSite) : f j = 0 := by
  apply le_antisymm (noPeak tail eq j)
  have t : Tendsto (fun i => -f i) cofinite (𝓝 0) := by simpa using tail.neg
  have h := noPeak t (fun i => by
    simp only [neg_sub_neg,← neg_sub (f i),mul_neg,Finset.sum_neg_distrib,eq,neg_zero]) j
  exact neg_nonpos.mp h

theorem noArea {f : CubicSite → ℂ} (tail : Tendsto f cofinite (𝓝 0))
    (eq : ∀ i, scalarC19Laplacian infiniteGeometry f i = 0)
    (j : CubicSite) : f j = 0 := by
  apply Complex.ext
  · apply noTail (f:=fun i => (f i).re) (by simpa [Function.comp_def] using (Complex.continuous_re.tendsto 0).comp tail) _ j
    intro i
    simpa [scalarC19Laplacian,Complex.re_sum,Complex.mul_re,nb] using congrArg Complex.re (eq i)
  · apply noTail (f:=fun i => (f i).im) (by simpa [Function.comp_def] using (Complex.continuous_im.tendsto 0).comp tail) _ j
    intro i
    simpa [scalarC19Laplacian,Complex.im_sum,Complex.mul_im,nb] using congrArg Complex.im (eq i)

end LightDeflection.Matter
