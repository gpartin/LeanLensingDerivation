import LightDeflection.Polar
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology


/-- Local pointwise decay only. No rate or absolute time sum required. -/
def fadesAt (q : History) (i : CubicSite) :=
  Tendsto (fun n => (q n).chi i 0) atTop (𝓝 0) ∧
  Tendsto (fun n => (q n).psi i 0) atTop (𝓝 0)
def limited (f : ℕ → ℂ) := ∃ M : ℝ, ∀ᶠ n in atTop, ‖f n‖ ≤ M

structure Clears (q : History) (D : Patch) : Prop where
  fade : ∀ i ∈ expand D, fadesAt q i
  onsite : ∀ i ∈ D, limited (fun n => onC (q n) i 0) ∧ limited (fun n => onP (q n) i 0)
  pulls : ∀ i ∈ expand D, ∀ j ∈ expand D, limited (fun n => pullC (q n) i j 0) ∧
    limited (fun n => pullP (q n) i j 0)

private theorem dotZero {x y : ℕ → ℂ} (h : limited x) (k : Tendsto y atTop (𝓝 0)) :
    Tendsto (fun n => dotR (x n) (y (n+1))) atTop (𝓝 0) := by
  obtain ⟨M,m⟩ := h
  have z := ((tendsto_add_atTop_iff_nat 1).mpr k).norm.const_mul M
  rw [norm_zero,mul_zero] at z
  apply squeeze_zero_norm' _ z
  filter_upwards [m] with n hn
  rw [Real.norm_eq_abs,dotR]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,norm_star]
  exact mul_le_mul_of_nonneg_right hn (norm_nonneg _)

variable {q : History} {D : Patch}

theorem kineticZero {i : CubicSite} (h : fadesAt q i) :
    Tendsto (fun n => motion q n 0 i) atTop (𝓝 0) := by
  have zero (x : ℕ → ℂ) (f : Tendsto x atTop (𝓝 0)) :
      Tendsto (fun n => kinetic (x n) (x (n+1))) atTop (𝓝 0) := by
    have a := ((((tendsto_add_atTop_iff_nat 1).mpr f).sub f).norm.pow 2).div_const
      (2*(1/19:ℝ)^2)
    simpa [kinetic,Complex.normSq_eq_norm_sq] using a
  simpa only [zero_add,motion] using
    (zero (fun n => (q n).chi i 0) h.1).add (zero (fun n => (q n).psi i 0) h.2)

theorem polarZero (h : Clears q D) (i : CubicSite) (hi : i ∈ D) :
    Tendsto (fun n => polarization (q n) (q (n+1)) i) atTop (𝓝 0) := by
  have a : i ∈ expand D := Finset.mem_union_left _ hi
  have b (d) : nb i d ∈ expand D :=
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_image.mpr
      ⟨d,Finset.mem_univ _,rfl⟩⟩)
  have l (j) (hj : j ∈ expand D) (k) (hk : k ∈ expand D) :
      Tendsto (fun n => linkPair (q n) (q (n+1)) j k) atTop (𝓝 0) := by
    simpa only [zero_add,linkPair] using
      (dotZero (h.pulls j hj k hk).1 (h.fade j hj).1).add
      (dotZero (h.pulls j hj k hk).2 (h.fade j hj).2)
  have v (d : C19Neighbor) := (((((l i a _ (b d)).add
    (l _ (b d) i a)).div_const 2).sub (l i a i a)).const_mul (c19Weight d))
  have c := ((dotZero (h.onsite i hi).1 (h.fade i a).1).div_const 2).add
    ((dotZero (h.onsite i hi).2 (h.fade i a).2).div_const 2)
  simpa [polarization] using c.add (tendsto_finsetSum Finset.univ (fun d _ => v d))

theorem clearedBalance (h : Clears q D) (b : ℤ) :
    Tendsto (balanceMoment q b D) atTop (𝓝 0) := by
  have a (i) (hi : i ∈ D) :=
    (kineticZero (h.fade i (Finset.mem_union_left _ hi))).const_mul (arm b i)
  have c (i) (hi : i ∈ D) := (polarZero h i hi).const_mul (arm b i)
  unfold balanceMoment moment
  simpa using!
    (tendsto_finsetSum D a).sub (tendsto_finsetSum D c)

end LightDeflection.Dynamic
