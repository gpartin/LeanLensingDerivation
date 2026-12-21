import LightDeflection.BodyCore
import LightDeflection.BodyCalibration
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

/-- Rightmost maximizer argument of BodyTail, retaining a strict deficit. -/
theorem peakDeficit {f : CubicSite → ℝ} (tail : Tendsto f cofinite (𝓝 0))
    {j : CubicSite} (pos : 0 < f j) :
    ∃ i, (∀ l, f l ≤ f i) ∧ 0 < ∑ d, c19Weight d * (f i - f (nb i d)) := by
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
  refine ⟨i, fun l => (high l).trans ki, ?_⟩
  apply Finset.sum_pos'
  · exact fun d _ => mul_nonneg (w d).le (sub_nonneg.mpr ((high _).trans ki))
  · refine ⟨0,Finset.mem_univ _,mul_pos (w 0) (sub_pos.mpr ?_)⟩
    by_contra! bad
    have t := right (nb i 0) (peaks.mem_toFinset.mpr (ki.trans bad))
    norm_num [stepAt,c19Coord] at t

def pairC (a b : C3) := ∑ k, star (a k) * b k

theorem densityGap (x y : C3) :
    density x - density y ≤ 2 * (pairC x (fun k => x k - y k)).re := by
  simp only [density,pairC,Complex.re_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro k _
  have t := Complex.normSq_nonneg (x k - y k)
  simp [Complex.normSq_apply,Complex.mul_re] at t ⊢
  linarith

theorem areaGap (w : CubicSite → C3) (i : CubicSite) :
    ∑ d, c19Weight d * (density (w i) - density (w (nb i d))) ≤
      2 * (pairC (w i) (lap w i)).re := by
  unfold pairC lap scalarC19Laplacian
  simp only [Finset.mul_sum,Complex.re_sum]
  rw [Finset.sum_comm (s := Finset.univ (α:=Fin 3))]
  apply Finset.sum_le_sum
  intro d _
  have hd : 0 < c19Weight d := by unfold c19Weight; split <;> norm_num
  apply (mul_le_mul_of_nonneg_left (densityGap (w i) (w (nb i d))) hd.le).trans_eq
  simp only [pairC,Complex.re_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp [nb,Complex.mul_re,Complex.mul_im]
  ring

theorem wedgePeak {q : Q} (tail : ∀ k, Tendsto (fun i => W q i k) cofinite (𝓝 0))
    {j : CubicSite} (active : W q j ≠ 0) :
    ∃ i, (∀ l, density (W q l) ≤ density (W q i)) ∧
      0 < (pairC (W q i) (lap (W q) i)).re := by
  have t : Tendsto (fun i => density (W q i)) cofinite (𝓝 0) := by
    have a (k : Fin 3) : Tendsto (fun i => Complex.normSq (W q i k)) cofinite (𝓝 0) := by
      simpa [Function.comp_def] using (Complex.continuous_normSq.tendsto 0).comp (tail k)
    simpa [density,Fin.sum_univ_succ] using (a 0).add ((a 1).add (a 2))
  have p : 0 < density (W q j) := by
    obtain ⟨k,h⟩ := Function.ne_iff.mp active
    exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
      ⟨k,Finset.mem_univ _,Complex.normSq_pos.mpr h⟩
  obtain ⟨i,m,z⟩ := peakDeficit t p
  exact ⟨i,m,by linarith [(lt_of_lt_of_le z (areaGap (W q) i))]⟩

end LightDeflection.Matter
