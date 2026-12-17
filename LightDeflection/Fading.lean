import LightDeflection.PumpMirror
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology


variable {q : History} {D : Patch}

private theorem centeredDot {x y : ℕ → ℂ} (h : limited x) (k : Tendsto y atTop (𝓝 0)) :
    Tendsto (fun n => dotR (x (n+1)) (y (n+2)-y n)) atTop (𝓝 0) := by
  obtain ⟨M,m⟩ := h
  have z := (((tendsto_add_atTop_iff_nat 2).mpr k).sub k).norm.const_mul M
  rw [sub_zero,norm_zero,mul_zero] at z
  apply squeeze_zero_norm' _ z
  filter_upwards [eventually_atTop.2 (show ∃ n, ∀ b ≥ n, ‖x (b+1)‖ ≤ M by
    obtain ⟨n,r⟩ := eventually_atTop.1 m
    exact ⟨n,fun b hb => r _ (by omega)⟩)] with n hn
  rw [Real.norm_eq_abs,dotR]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,norm_star]
  exact mul_le_mul_of_nonneg_right hn (norm_nonneg _)

theorem currentFades (h : Clears q D) {i : CubicSite} (hi : i ∈ D) (d : C19Neighbor) :
    Tendsto (fun n => current q n 0 i d) atTop (𝓝 0) := by
  have a : i ∈ expand D := Finset.mem_union_left _ hi
  have b : nb i d ∈ expand D :=
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_image.mpr
      ⟨d,Finset.mem_univ _,rfl⟩⟩)
  have l (j) (hj : j ∈ expand D) (k) (hk : k ∈ expand D) :
      Tendsto (fun n => feed q n 0 j k) atTop (𝓝 0) := by
    simpa only [zero_add,feed,dc,dp] using
      (centeredDot (h.pulls j hj k hk).1 (h.fade j hj).1).add
      (centeredDot (h.pulls j hj k hk).2 (h.fade j hj).2)
  simpa [current] using (((l i a _ b).sub (l _ b i a)).const_mul (c19Weight d)).div_const 2

theorem pumpLedger (hq : Stage1.FreelyEvolves Wave.tick q) (i : CubicSite) (n : ℕ) :
    pump (q n) (q (n+1)) i =
      polarization (q n) (q (n+1)) i - polarization (q (n+1)) (q (n+2)) i +
      (motion q (n+1) 0 i - motion q n 0 i) - ∑ d, current q n 0 i d := by
  rw [← driftChanges,driftEq,ledger hq n 0 i,polarWork]
  ring

theorem pumpFades (hq : Stage1.FreelyEvolves Wave.tick q) (h : Clears q D)
    (i : CubicSite) (hi : i ∈ D) :
    Tendsto (fun n => pump (q n) (q (n+1)) i) atTop (𝓝 0) := by
  have p := polarZero h i hi
  have k := kineticZero (h.fade i (Finset.mem_union_left _ hi))
  have l := p.sub ((tendsto_add_atTop_iff_nat 1).mpr p)
  have r := ((tendsto_add_atTop_iff_nat 1).mpr k).sub k
  have s := tendsto_finsetSum Finset.univ (fun d _ => currentFades h hi d)
  simp_rw [pumpLedger hq]
  simpa using! (l.add r).sub s

theorem changeFades (hq : Stage1.FreelyEvolves Wave.tick q) (h : Clears q D) (b : ℤ) :
    Tendsto (changingMoment q b D) atTop (𝓝 0) := by
  unfold changingMoment
  simpa using! tendsto_finsetSum D (fun i hi => (pumpFades hq h i hi).const_mul (arm b i))

theorem edgeFades (h : Clears q D) (b : ℤ) :
    Tendsto (boundaryMoment q b D) atTop (𝓝 0) := by
  let S := (D ×ˢ (Finset.univ : Finset C19Neighbor)).filter fun p => nb p.1 p.2 ∉ D
  have a (p) (hp : p ∈ S) := (currentFades h
    (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1 p.2).const_mul
      (arm b p.1 + arm b (nb p.1 p.2))
  unfold boundaryMoment
  simpa [S] using! tendsto_finsetSum S a

end LightDeflection.Dynamic
