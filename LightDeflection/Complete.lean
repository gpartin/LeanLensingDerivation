import LightDeflection.Aperture
import LightDeflection.Variation
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- The sums run over time at a fixed detector. No exchange of an infinite
observation window and a weak-source derivative without a tail estimate. -/
def sample (U : ℝ → ℕ → ℝ) (s : ℝ) (n : ℕ) := U s (n+1) - U s n
def collected (U : ℝ → ℕ → ℝ) (s : ℝ) := ∑' n, sample U s n
def sensitivitySum (U : ℝ → ℕ → ℝ) :=
  ∑' n, deriv (fun s => sample U s n) 0

structure Tail (U : ℝ → ℕ → ℝ) (B : ℕ → ℝ) : Prop where
  total : Summable B
  bound : ∀ᶠ s : ℝ in 𝓝 0, ∀ n, ‖sample U s n‖ ≤ B n ∧
    ‖s⁻¹ * (sample U s n - sample U 0 n)‖ ≤ B n

theorem collect {U : ℝ → ℕ → ℝ} {B : ℕ → ℝ} (h : Tail U B)
    (start : ∀ s, U s 0 = 0) (smooth : ∀ n, DifferentiableAt ℝ (fun s => U s n) 0) :
    (∀ᶠ s : ℝ in 𝓝 0, Tendsto (U s) atTop (𝓝 (collected U s))) ∧
    HasDerivAt (collected U) (sensitivitySum U) 0 ∧
    Summable (fun n => deriv (fun s => sample U s n) 0) := by
  have sum (s : ℝ) (b : ∀ n, ‖sample U s n‖ ≤ B n) : Summable (sample U s) :=
    h.total.of_norm_bounded b
  have z := sum 0 (fun n => (h.bound.self_of_nhds n).1)
  let f : ℝ → ℕ → ℝ := fun s n => s⁻¹ * (sample U s n - sample U 0 n)
  let g : ℕ → ℝ := fun n => deriv (fun s => sample U s n) 0
  have dh (n : ℕ) : Tendsto (fun s => f s n) (𝓝[≠] 0) (𝓝 (g n)) := by
    have d : DifferentiableAt ℝ (fun s => sample U s n) 0 := (smooth (n+1)).sub (smooth n)
    simpa only [f,g,zero_add,smul_eq_mul] using d.hasDerivAt.tendsto_slope_zero
  have bound := h.bound.filter_mono (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
  have fb : ∀ᶠ s : ℝ in 𝓝[≠] 0, ∀ n, ‖f s n‖ ≤ B n :=
    bound.mono fun s hs n => (hs n).2
  refine ⟨?_,?_,?_⟩
  · filter_upwards [h.bound] with s hs
    have l := (sum s (fun n => (hs n).1)).hasSum.tendsto_sum_nat
    simpa only [collected,sample,Finset.sum_range_sub,start,sub_zero] using l
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    apply (tendsto_tsum_of_dominated_convergence h.total dh fb).congr'
    filter_upwards [bound] with s hs
    have y := sum s (fun n => (hs n).1)
    simp only [f,zero_add,smul_eq_mul,collected,tsum_mul_left,y.tsum_sub z]
  · refine h.total.of_norm_bounded ?_
    intro n
    exact le_of_tendsto (dh n).norm (fb.mono fun _ hs => hs n)

structure Experiment where
  a : Launch
  e : ℝ
  A : Patch
  c : ℤ
  D : Patch
  b : ℤ
  aperture : reflected b D = D
  launch : reflected b A = A

def recordAt (x : Experiment) (k : Fin 3) (axis : C19Neighbor → ℝ) (s : ℝ) (N : ℕ) :=
  contrast x.a x.e x.A x.c s x.D N k axis

theorem zeroSide (x : Experiment) (k : Fin 3) (N : ℕ) :
    recordAt x k sideways 0 N = 0 :=
  noBias x.a x.e x.c (Or.inr rfl) x.launch x.aperture N k

theorem finiteResponse (x : Experiment) (k : Fin 3) (N : ℕ)
    (pos : 0 < recordAt x k forward 0 N) :
    HasDerivAt (fun s => recordAt x k sideways s N / recordAt x k forward s N)
      (deriv (fun s => recordAt x k sideways s N) 0 / recordAt x k forward 0 N) 0 := by
  have d (v) : DifferentiableAt ℝ (fun s => recordAt x k v s N) 0 :=
    contrastSmooth _ _ _ _ _ _ _ _
  convert (d sideways).hasDerivAt.div (d forward).hasDerivAt pos.ne' using 1
  rw [zeroSide,zero_mul,sub_zero]
  field_simp

theorem longWindow (x : Experiment) (k : Fin 3) (v : C19Neighbor → ℝ)
    {B : ℕ → ℝ} (h : Tail (recordAt x k v) B) :
    (∀ᶠ s : ℝ in 𝓝 0, Tendsto (recordAt x k v s) atTop (𝓝 (collected (recordAt x k v) s))) ∧
    HasDerivAt (collected (recordAt x k v)) (sensitivitySum (recordAt x k v)) 0 ∧
    Summable (fun n => deriv (fun s => sample (recordAt x k v) s n) 0) :=
  collect h (by intro s; simp [recordAt,contrast,window])
    (fun n => contrastSmooth _ _ _ _ _ _ _ _)

theorem completeResponse (x : Experiment) (k : Fin 3) {B C : ℕ → ℝ}
    (hb : Tail (recordAt x k sideways) B) (hc : Tail (recordAt x k forward) C)
    (pos : 0 < collected (recordAt x k forward) 0) :
    let T := collected (recordAt x k sideways)
    let S := collected (recordAt x k forward)
    let rate := sensitivitySum (recordAt x k sideways)
    HasDerivAt (fun s => T s / S s) (rate / S 0) 0 ∧
    (deriv (fun s => T s / S s) 0 < 0 ↔ rate < 0) := by
  intro T S rate
  have u := (longWindow x k sideways hb).2.1
  have v := (longWindow x k forward hc).2.1
  have base : collected (recordAt x k sideways) 0 = 0 := by
    simp [collected,sample,zeroSide]
  have d : HasDerivAt (fun s => T s / S s) (rate / S 0) 0 := by
    convert u.div v pos.ne' using 1
    unfold rate S
    rw [base,zero_mul,sub_zero]
    field_simp
  exact ⟨d,by rw [d.deriv,div_lt_iff₀ pos,zero_mul]⟩

theorem remainingBound (x : Experiment) (k : Fin 3) (N : ℕ) {B : ℕ → ℝ}
    (hb : Tail (recordAt x k sideways) B) :
    let T := recordAt x k sideways
    |sensitivitySum T - deriv (fun s => T s N) 0| ≤ ∑' n, B (n+N) := by
  intro T
  let g := fun n => deriv (fun s => sample T s n) 0
  have smooth (n) : DifferentiableAt ℝ (fun s => T s n) 0 :=
    contrastSmooth _ _ _ _ _ _ _ _
  have lim (n : ℕ) : ‖g n‖ ≤ B n := by
    have d : DifferentiableAt ℝ (fun s => sample T s n) 0 := (smooth (n+1)).sub (smooth n)
    apply le_of_tendsto d.hasDerivAt.tendsto_slope_zero.norm
    filter_upwards [hb.bound.filter_mono (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))] with s hs
    simpa only [zero_add,smul_eq_mul] using (hs n).2
  have part : ∑ n ∈ Finset.range N, g n = deriv (fun s => T s N) 0 := by
    have eq (n : ℕ) : g n = deriv (fun s => T s (n+1)) 0 - deriv (fun s => T s n) 0 :=
      ((smooth (n+1)).hasDerivAt.sub (smooth n).hasDerivAt).deriv
    simp_rw [eq]
    rw [Finset.sum_range_sub (fun m => deriv (fun s => T s m) 0)]
    have init : (fun s => T s 0) = fun _ => 0 := by
      funext s; simp [T,recordAt,contrast,window]
    rw [init,deriv_const,sub_zero]
  have sg : Summable g := (longWindow x k sideways hb).2.2
  change |(∑' n, g n) - _| ≤ _
  rw [← sg.sum_add_tsum_nat_add N,part,add_sub_cancel_left,← Real.norm_eq_abs]
  have tail := (summable_nat_add_iff N).mpr hb.total
  have sn : Summable (fun n => ‖g (n+N)‖) := (tail.of_norm_bounded (fun n => lim (n+N))).norm
  exact (norm_tsum_le_tsum_norm sn).trans (sn.tsum_le_tsum (fun n => lim (n+N)) tail)

end LightDeflection.Dynamic
