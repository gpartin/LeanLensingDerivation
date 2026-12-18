import LightDeflection.FiniteHeading
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Aperture
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- The zero-source record may converge conditionally. Only the source
difference quotients need an absolutely summable bound, from the right. -/
def Controls (U : ℝ → ℕ → ℝ) (B : ℕ → ℝ) : Prop :=
  Summable B ∧ ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ n,
    ‖(sample U s n - sample U 0 n)/s‖ ≤ B n

def completion (U : ℝ → ℕ → ℝ) (z s : ℝ) :=
  z + ∑' n, (sample U s n - sample U 0 n)

def increments (d : ℕ → ℝ) (n : ℕ) := d (n+1)-d n

theorem completeRight {U : ℝ → ℕ → ℝ} {B d : ℕ → ℝ} {z : ℝ}
    (base : Tendsto (U 0) atTop (𝓝 z)) (start : ∀ s, U s 0 = 0)
    (h : Controls U B) (slope : ∀ n, Right (fun s => U s n) (d n)) :
    (∀ᶠ s in 𝓝[>] (0:ℝ), Tendsto (U s) atTop (𝓝 (completion U z s))) ∧
    Right (completion U z) (∑' n, increments d n) ∧
    (∀ n, ‖increments d n‖ ≤ B n) := by
  let f := fun (s : ℝ) (n : ℕ) => (sample U s n - sample U 0 n)/s
  have dh (n) : Tendsto (fun s => f s n) (𝓝[>] 0) (𝓝 (increments d n)) :=
    rightSub (slope (n+1)) (slope n)
  have bound : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ n, ‖f s n‖ ≤ B n := h.2
  refine ⟨?_,?_,fun n => le_of_tendsto (dh n).norm (bound.mono fun _ hs => hs n)⟩
  · filter_upwards [bound,self_mem_nhdsWithin] with s hs pos
    have sm := (h.1.of_norm_bounded hs).mul_right s
    have p : 0<s := pos
    simp only [f,div_mul_cancel₀ _ p.ne'] at sm
    apply (base.add sm.hasSum.tendsto_sum_nat).congr
    intro n
    rw [Finset.sum_sub_distrib]
    simp only [sample,Finset.sum_range_sub,start,sub_zero]
    ring
  · apply (tendsto_tsum_of_dominated_convergence h.1 dh bound).congr
    intro s
    simp only [f,completion,sub_self,tsum_zero,add_zero,add_sub_cancel_left,
      div_eq_mul_inv,tsum_mul_right]

theorem rateError {d B : ℕ → ℝ} (h : Summable B)
    (hd : ∀ n, ‖increments d n‖ ≤ B n) (z : d 0 = 0) (N : ℕ) :
    |(∑' n, increments d n) - d N| ≤ ∑' n, B (n+N) := by
  have sm : Summable (increments d) := h.of_norm_bounded hd
  rw [← sm.sum_add_tsum_nat_add N]
  have cut : (∑ n ∈ Finset.range N, increments d n) = d N := by
    simp only [increments,Finset.sum_range_sub,z,sub_zero]
  rw [cut,add_sub_cancel_left,← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm (summable_nat_add_iff N |>.mpr sm).norm).trans
    (Summable.tsum_le_tsum (fun n => hd (n+N))
      ((summable_nat_add_iff N).mpr sm).norm ((summable_nat_add_iff N).mpr h))

end LightDeflection.Dynamic.Flyby.Aperture
