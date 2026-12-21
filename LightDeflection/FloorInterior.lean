import LightDeflection.FloorFields
import LightDeflection.FloorMean
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

/-- A unit of work retained for j further samples contributes j times. -/
def retainedLater (n m : ℕ) := pitchStep n *
  ∑ k ∈ Finset.Ico m (76*n), (((76*n:ℕ):ℝ) - (k:ℝ)) *
    (springPay n k (2*m) + siteWork n k (2*m))

theorem weightedWork (n m N : ℕ) (hn : 0 < n) (h : m ≤ N) :
    (∑ k ∈ Finset.Ico m N, ((N:ℝ) - (k:ℝ)) *
      (springPay n k (2*m) + siteWork n k (2*m))) =
      sumMotion n (2*m) N - ((N:ℝ)+1-m)*motionAt n (2*m) m := by
  let f := motionAt n (2*m)
  let g (k : ℕ) := ((N:ℝ)+1-k)*f k
  have a (k : ℕ) : ((N:ℝ) - (k:ℝ)) * (springPay n k (2*m) + siteWork n k (2*m)) =
      (g (k+1) - g k) + f k := by
    rw [← paidStep]
    unfold g f
    push_cast
    ring
  have e : ∑ k ∈ Finset.range m, f k = 0 :=
    Finset.sum_eq_zero fun k hk => stillMotion _ _ _ hn (by have := Finset.mem_range.mp hk; omega)
  simp_rw [a]
  rw [Finset.sum_add_distrib,Finset.sum_Ico_sub g h,Finset.sum_Ico_eq_sub _ h,e,
    sumMotion,Finset.sum_range_succ]
  unfold g f
  ring

theorem meanRemainder (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (r : m ≤ 2*n) :
    0 ≤ workMean n m - retainedLater n m ∧
    workMean n m - retainedLater n m ≤ 76 * motionAt n (2*m) m := by
  rw [meanExact n m hn hm,retainedLater,weightedWork _ _ _ hn (by omega)]
  have u : (1:ℝ) ≤ m := by exact_mod_cast hm
  have v : (m:ℝ) ≤ 2*n := by exact_mod_cast r
  push_cast
  rw [← mul_sub,sub_sub_cancel,← mul_assoc]
  refine ⟨mul_nonneg (mul_nonneg (by unfold pitchStep PulseSpeed.mesh; positivity)
    (by linarith)) (motionPos ..),mul_le_mul_of_nonneg_right ?_ (motionPos ..)⟩
  rw [pitchStep,PulseSpeed.mesh,inv_mul_le_iff₀ (by positivity : 0 < (n:ℝ))]
  linarith

theorem meanDifference (m : ℕ → ℕ) (r : ∀ n, n ≤ m n ∧ m n ≤ 2*n) :
    Tendsto (fun n => workMean n (m n) - retainedLater n (m n)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact ha.trans_le (meanRemainder n _ hn (hn.trans_le (r n).1) (r n).2).1
  · intro b hb
    filter_upwards [eventually_gt_atTop (0:ℕ),
      edgeVanishes m (fun n => (r n).1) (by positivity : 0 < b/76)] with n hn e
    have a := e (m n+1) (by omega)
    rw [edgeSum,Finset.sum_Ico_succ_top le_rfl] at a
    simp at a
    exact (meanRemainder n _ hn (hn.trans_le (r n).1) (r n).2).2.trans_lt (by linarith)

theorem laterIff (m : ℕ → ℕ) (r : ∀ n, n ≤ m n ∧ m n ≤ 2*n) :
    sustained (fun n => workMean n (m n)) ↔ sustained (fun n => retainedLater n (m n)) := by
  constructor
  · rintro ⟨c,hc,h⟩
    refine ⟨c/2,by positivity,?_⟩
    filter_upwards [h,(meanDifference m r).eventually
      (gt_mem_nhds (by positivity : 0 < c/2))] with n u v
    change workMean n (m n) - retainedLater n (m n) < c/2 at v
    linarith
  · rintro ⟨c,hc,h⟩
    refine ⟨c,hc,?_⟩
    filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n u hn
    exact u.trans (sub_nonneg.mp (meanRemainder n _ hn (hn.trans_le (r n).1) (r n).2).1)

end LightDeflection.Receiver
