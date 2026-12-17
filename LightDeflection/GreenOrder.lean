import LightDeflection.Mirror
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology


def lateral (i : CubicSite) : ℤ := i 1-i 2
def greenDiff (b : ℤ) (i : CubicSite) := c19SliceKernel i - c19SliceKernel (mirror b i)

theorem stepAt (i : CubicSite) (d : C19Neighbor) (k : Fin 3) :
    nb i d k = i k + c19Coord k d := rfl

theorem greenEquation {b : ℤ} (hb : 0 < b) (i : CubicSite) (hi : lateral i < b) :
    radialLaplacian infiniteGeometry (greenDiff b) i = if i = 0 then 1 else 0 := by
  have m : mirror b i ≠ 0 := by
    intro e
    have r : lateral (mirror b i) = 2*b-lateral i := by simp [lateral,mirror]; ring
    rw [e,show lateral 0 = 0 by rfl] at r
    omega
  have turnEq : radialLaplacian infiniteGeometry (c19SliceKernel ∘ mirror b) i =
      radialLaplacian infiniteGeometry c19SliceKernel (mirror b i) := by
    unfold radialLaplacian
    apply Fintype.sum_equiv flipDir
    intro d
    simp only [Function.comp_apply,normalizedWeight,keepWeight,
      ← show nb = infiniteGeometry.neighbor from rfl,mirroredNeighbor]
  rw [← c19_slice_kernel_fundamental i]
  have z := turnEq.trans (c19_slice_kernel_fundamental _)
  rw [ite_eq_right m] at z
  rw [← sub_zero (radialLaplacian infiniteGeometry c19SliceKernel i),← z]
  unfold radialLaplacian
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  simp only [greenDiff,Function.comp_apply]
  ring

private theorem crosses {b : ℤ} {i : CubicSite} (hi : lateral i < b)
    {d : C19Neighbor} (hd : b < lateral (nb i d)) : nb i d = mirror b i := by
  have r : c19Coord 1 d-c19Coord 2 d ≤ 2 ∧
      (c19Coord 1 d-c19Coord 2 d = 2 → d = 16) := by clear hd; revert d; decide
  simp only [lateral,stepAt] at hi hd
  have t : d = 16 := r.2 (by omega)
  subst d
  funext k
  fin_cases k <;> norm_num [mirror,stepAt,c19Coord] <;> omega

private theorem closer (i : CubicSite) (hi : i ≠ 0) {b : ℤ}
    (hb : 0 < b) (h : lateral i < b) :
    ∃ d : C19Neighbor, lateral (nb i d) < b ∧
      (nb i d 0).natAbs+(nb i d 1).natAbs+(nb i d 2).natAbs <
        (i 0).natAbs+(i 1).natAbs+(i 2).natAbs := by
  have hn : ¬ (i 0=0 ∧ i 1=0 ∧ i 2=0) := by
    rintro ⟨u,v,w⟩; apply hi; funext k; fin_cases k <;> assumption
  unfold lateral at *
  by_cases a : i 0 > 0
  · exact ⟨1,by norm_num [stepAt,c19Coord]; omega⟩
  by_cases a' : i 0 < 0
  · exact ⟨0,by norm_num [stepAt,c19Coord]; omega⟩
  by_cases p : i 1 > 0
  · exact ⟨3,by norm_num [stepAt,c19Coord]; omega⟩
  by_cases q : i 2 < 0
  · exact ⟨4,by norm_num [stepAt,c19Coord]; omega⟩
  by_cases r : i 1 < 0
  · exact ⟨2,by norm_num [stepAt,c19Coord]; omega⟩
  exact ⟨5,by norm_num [stepAt,c19Coord]; omega⟩

/-- A nonpositive minimum in the open half space would propagate to
the pole. Edges crossing the boundary without touching it are mirrors. -/
private theorem noMin {b : ℤ} (hb : 0 < b) (i : CubicSite)
    (hi : lateral i < b) (neg : greenDiff b i ≤ 0)
    (low : ∀ j, lateral j < b → greenDiff b i ≤ greenDiff b j) : False := by
  have le (d : C19Neighbor) : greenDiff b i ≤ greenDiff b (nb i d) := by
    rcases lt_trichotomy (lateral (nb i d)) b with l|e|r
    · exact low _ l
    · have fixed : mirror b (nb i d) = nb i d := by
        unfold lateral at e
        funext k; fin_cases k <;> simp [mirror] <;> omega
      change greenDiff b i ≤ c19SliceKernel (nb i d)-c19SliceKernel (mirror b (nb i d))
      rw [fixed,sub_self]; exact neg
    · rw [crosses hi r,greenDiff,greenDiff,twice]
      unfold greenDiff at neg
      linarith
  have all (d : C19Neighbor) : 0 ≤ normalizedWeight d * (greenDiff b (nb i d)-greenDiff b i) :=
    mul_nonneg (by unfold normalizedWeight c19Weight; split <;> norm_num) (sub_nonneg.mpr (le d))
  have eq := greenEquation hb i hi
  have sum : (∑ d, normalizedWeight d * (greenDiff b (nb i d)-greenDiff b i)) =
      -(if i = 0 then 1 else 0) := by
    rw [← eq,radialLaplacian,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun d _ => by unfold nb; ring
  by_cases origin : i = 0
  · rw [ite_eq_left origin] at sum
    linarith [Finset.sum_nonneg (s:=Finset.univ) (fun d _ => all d)]
  rw [ite_eq_right origin,neg_zero] at sum
  obtain ⟨d,inside,sm⟩ := closer i origin hb hi
  have ze := (Finset.sum_eq_zero_iff_of_nonneg (fun d _ => all d)).mp sum d (Finset.mem_univ _)
  have wt : 0 < normalizedWeight d := by unfold normalizedWeight c19Weight; split <;> norm_num
  have e := sub_eq_zero.mp ((mul_eq_zero.mp ze).resolve_left wt.ne')
  exact noMin hb (nb i d) inside (e.symm ▸ neg) (fun j hj => e.trans_le (low j hj))
termination_by (i 0).natAbs+(i 1).natAbs+(i 2).natAbs

theorem greenOrder {b : ℤ} (hb : 0 < b) (i : CubicSite) (hi : lateral i < b) :
    c19SliceKernel (mirror b i) < c19SliceKernel i := by
  have nonneg (j : CubicSite) (hj : lateral j < b) : 0 ≤ greenDiff b j := by
    by_contra! neg
    have m := (Function.Involutive.injective (twice b)).tendsto_cofinite
    have decay : Tendsto (greenDiff b) cofinite (𝓝 0) := by
      unfold greenDiff
      simpa [Function.comp_def] using Stage2.kernel_decay.sub (Stage2.kernel_decay.comp m)
    have small : Set.Finite {k : CubicSite | lateral k < b ∧ greenDiff b k ≤ greenDiff b j} := by
      have h := (Filter.eventually_cofinite.mp (decay.eventually (lt_mem_nhds neg)))
      exact h.subset fun k hk => not_lt.mpr hk.2
    obtain ⟨k,tmp,h⟩ := small.toFinset.exists_min_image (greenDiff b)
      ⟨j,small.mem_toFinset.mpr ⟨hj,le_rfl⟩⟩
    have hk := small.mem_toFinset.mp tmp
    apply noMin hb k hk.1 (hk.2.trans neg.le)
    intro l hl
    by_cases el : greenDiff b l ≤ greenDiff b j
    · exact h l (small.mem_toFinset.mpr ⟨hl,el⟩)
    · exact hk.2.trans (le_of_not_ge el)
  apply sub_pos.mp
  by_contra! h
  exact noMin hb i hi h (fun j hj => h.trans (nonneg j hj))

end LightDeflection.Dynamic
