import LightDeflection.Complete
import LightDeflection.Gate
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology


theorem central (x : Experiment) (h : x.b = 0) (k : Fin 3) (s : ℝ) :
    HasSum (sample (recordAt x k sideways) s) 0 := by
  have z (n) : recordAt x k sideways s n = 0 :=
    noBias x.a x.e x.c (Or.inl h) x.launch x.aperture n k
  have eq : sample (recordAt x k sideways) s = fun _ => 0 := by funext n; simp [sample,z]
  rw [eq]
  exact hasSum_zero

theorem collectedBound (x : Experiment) (k : Fin 3) (v : C19Neighbor → ℝ) (N : ℕ)
    {B : ℕ → ℝ} (h : Tail (recordAt x k v) B) :
    let U := recordAt x k v
    |collected U 0 - U 0 N| ≤ ∑' n, B (n+N) := by
  intro U
  have b (n : ℕ) : ‖sample U 0 n‖ ≤ B n := (h.bound.self_of_nhds n).1
  have sm : Summable (sample U 0) := h.total.of_norm_bounded b
  have z : U 0 0 = 0 := by simp [U,recordAt,contrast,window]
  have part : ∑ n ∈ Finset.range N, sample U 0 n = U 0 N := by
    rw [show sample U 0 = (fun n => U 0 (n+1)-U 0 n) from rfl,Finset.sum_range_sub,z,sub_zero]
  rw [collected,← sm.sum_add_tsum_nat_add N,part,add_sub_cancel_left,← Real.norm_eq_abs]
  have tail := (summable_nat_add_iff N).mpr h.total
  have sn : Summable (fun n => ‖sample U 0 (n+N)‖) := (tail.of_norm_bounded (fun n => b (n+N))).norm
  exact (norm_tsum_le_tsum_norm sn).trans (sn.tsum_le_tsum (fun n => b (n+N)) tail)

def ratio (x : Experiment) (k : Fin 3) (s : ℝ) :=
  collected (recordAt x k sideways) s / collected (recordAt x k forward) s

/-- For positive impact a negative ratio is inward. The forward total and
the sign of the weak turn can both be certified using finite data and
absolute tail budgets. Neither budget follows from first arrival. -/
theorem signTest (x : Experiment) (k : Fin 3) (N : ℕ) {B C : ℕ → ℝ}
    (hb : Tail (recordAt x k sideways) B) (hc : Tail (recordAt x k forward) C)
    (bright : (∑' n, C (n+N)) < recordAt x k forward 0 N) :
    let rate := deriv (fun s => recordAt x k sideways s N) 0
    let err := ∑' n, B (n+N)
    0 < collected (recordAt x k forward) 0 ∧
    (rate < -err → deriv (ratio x k) 0 < 0) ∧
    (err < rate → 0 < deriv (ratio x k) 0) := by
  intro rate err
  have p : 0 < collected (recordAt x k forward) 0 := by
    linarith [(abs_le.mp (collectedBound x k forward N hc)).1]
  have h : |sensitivitySum (recordAt x k sideways)-rate| ≤ err := remainingBound x k N hb
  have d := (completeResponse x k hb hc p).1.deriv
  refine ⟨p,?_,?_⟩
  · intro hi
    apply (completeResponse x k hb hc p).2.mpr
    linarith [(abs_le.mp h).2]
  · intro ho
    unfold ratio
    rw [d]
    exact div_pos (by linarith [(abs_le.mp h).1]) p

end LightDeflection.Dynamic
