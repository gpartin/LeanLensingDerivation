import LightDeflection.FloorFront
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

/-- Sum the moving boundary over an arbitrary number of updates. -/
def edgeSum (n m N : ℕ) := ∑ k ∈ Finset.Ico m N, motionAt n (2*k) k

theorem allowanceSum (m N : ℕ) (h : m ≤ N) :
    (∑ k ∈ Finset.Ico m N, contactAllowance k) =
      400/399 * (contactAllowance m - contactAllowance N) := by
  have a (k : ℕ) : contactAllowance k =
      400/399 * (contactAllowance k - contactAllowance (k+1)) := by
    unfold contactAllowance
    rw [pow_succ]
    ring
  have u := Finset.sum_congr (show Finset.Ico m N = Finset.Ico m N from rfl)
    (fun k _ => a k)
  rw [u,← Finset.mul_sum,Finset.sum_sub_distrib]
  have b := Finset.sum_Ico_sub contactAllowance h
  rw [Finset.sum_sub_distrib] at b
  linarith only [b]

theorem edgeCeiling (n m N : ℕ) (hn : 0 < n) (hm : 0 < m) (h : m ≤ N) :
    0 ≤ edgeSum n m N ∧
    edgeSum n m N ≤ 400/399 * (contactAllowance m - contactAllowance N) := by
  rw [← allowanceSum m N h]
  exact ⟨Finset.sum_nonneg fun _ _ => motionPos .., Finset.sum_le_sum fun k hk =>
    (frontBudget n k hn (hm.trans_le (Finset.mem_Ico.mp hk).1)).2⟩

theorem edgeVanishes (m : ℕ → ℕ) (r : ∀ n, n ≤ m n) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ n in atTop, ∀ N ≥ m n, edgeSum n (m n) N < ε := by
  have a := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/20)
    (by norm_num : (1:ℝ)/20 < 1)
  have b : Tendsto m atTop atTop := tendsto_atTop_mono r tendsto_id
  have c := (((a.comp b).pow 2).const_mul (361/2)).const_mul (400/399)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero,mul_zero] at c
  filter_upwards [eventually_gt_atTop (0:ℕ),c.eventually (gt_mem_nhds e)] with n hn d
  intro N h
  have q : 400/399 * contactAllowance (m n) < ε := d
  have p : 0 ≤ contactAllowance N := by unfold contactAllowance; positivity
  linarith only [q,p,(edgeCeiling n _ N hn (hn.trans_le (r n)) h).2]

theorem noPrefixFloor (m : ℕ → ℕ) (r : ∀ n, n ≤ m n) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ n in atTop, ∃ N ≥ m n,
      0 < exteriorPay n (2*m n) N - exteriorTaken n (2*m n) N ∧
      exteriorPay n (2*m n) N - exteriorTaken n (2*m n) N < ε ∧
      springTo n (2*m n) N - takenTo n (2*m n) N < ε := by
  filter_upwards [eventually_gt_atTop (0:ℕ),edgeVanishes m r e] with n hn a
  have hm := hn.trans_le (r n)
  have b := a (m n+1) (by omega)
  rw [edgeSum,Finset.sum_Ico_succ_top le_rfl] at b
  simp at b
  refine ⟨m n,le_rfl,?_⟩
  rw [contactOnly n _ hn hm,payPrefix _ _ _ hn (by omega)]
  exact ⟨(frontBudget n _ hn hm).1,b,b⟩

end LightDeflection.Receiver
