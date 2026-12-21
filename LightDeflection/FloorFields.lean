import LightDeflection.FloorSum
import LightDeflection.TravelSign
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

/-- All depths, including beyond the two designated receivers. -/
theorem frontSpring (n t : ℕ) (hn : 0 < n) :
    springTo n (2*(t+1)) (t+1) =
      dotR (valueAt n (t+2) (2*((t+1:ℕ):ℤ))) (valueAt n (t+1) (2*t)) := by
  have a := directTrace n (t+1) (2*((t+1:ℕ):ℤ))
  rw [directQuiet n (t+1) hn,edgeDebit,startQuiet _ _ (by omega),sub_zero] at a
  have d := incomingSplit n (2*(t+1)) (t+1)
  have b : exportTo n (2*(t+1)) (t+1) = 0 :=
    Finset.sum_eq_zero fun k hk => noFarContact n _ k hn (Finset.mem_range.mp hk)
  rw [b,add_zero,show ((2*(t+1):ℕ):ℤ) = 2*((t+1:ℕ):ℤ) by omega] at d
  obtain ⟨u,v,w⟩ := beforeTip n t hn
  rw [springTo,← d,sub_eq_zero.mp a.symm,contactTerm,contrast,u,v,w]
  simp [dotR]

theorem twoSides (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    |springTo n (2*(k+1)) (k+1)| + |takenTo n (2*(k+1)) (k+1)| ≤
      2 * contactAllowance k := by
  have b (x y : ℂ) : 2*|dotR x y| ≤ Complex.normSq x + Complex.normSq y := by
    have u := Complex.normSq_nonneg (x-y)
    have v := Complex.normSq_nonneg (x+y)
    rw [mul_comm,← le_div_iff₀ (by norm_num : (0:ℝ)<2),abs_le]
    simp [dotR,Complex.mul_re,Complex.normSq_apply] at u v ⊢
    constructor <;> linarith
  let a := springTo n (2*(k+1)) (k+1)
  let d := takenTo n (2*(k+1)) (k+1)
  have h : 361 * |a| ≤ motionAt n (2*(k+1)) (k+1) + motionAt n (2*k) k := by
    unfold a
    rw [frontSpring _ _ hn]
    linarith only [b (valueAt n (k+2) (2*((k+1:ℕ):ℤ))) (valueAt n (k+1) (2*k)),
      (firstPositive n k hn hk).1,(firstPositive n (k+1) hn (by omega)).1]
  have e : a - d = motionAt n (2*(k+1)) (k+1) := payPrefix _ _ _ hn (by omega)
  have v : |d| ≤ |a| + motionAt n (2*(k+1)) (k+1) := by
    rw [← e,abs_le]
    constructor <;> linarith only [neg_le_abs a,le_abs_self a,show 0 ≤ a-d by rw [e]; exact motionPos ..]
  have g : contactAllowance (k+1) = contactAllowance k / 400 := by
    unfold contactAllowance
    rw [pow_succ]
    ring
  change |a| + |d| ≤ _
  linarith only [v,h,g,(frontBudget n k hn hk).2,(frontBudget n (k+1) hn (by omega)).2,
    (frontBudget n k hn hk).1]

def edgeExchange (n m N : ℕ) :=
  ∑ k ∈ Finset.Ico m N, (|springTo n (2*(k+1)) (k+1)| + |takenTo n (2*(k+1)) (k+1)|)

theorem exchangeCeiling (n m N : ℕ) (hn : 0 < n) (hm : 0 < m) (h : m ≤ N) :
    edgeExchange n m N ≤ 800/399 * contactAllowance m := by
  have a := Finset.sum_le_sum (s:= Finset.Ico m N) fun k hk =>
    twoSides n k hn (hm.trans_le (Finset.mem_Ico.mp hk).1)
  rw [← Finset.mul_sum,allowanceSum _ _ h] at a
  have p : 0 ≤ contactAllowance N := by unfold contactAllowance; positivity
  unfold edgeExchange
  linarith only [a,p]

theorem exchangeVanishes (m : ℕ → ℕ) (r : ∀ n, n ≤ m n) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ n in atTop, ∀ N ≥ m n, edgeExchange n (m n) N < ε := by
  have a := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/20)
    (by norm_num : (1:ℝ)/20 < 1)
  have b : Tendsto m atTop atTop := tendsto_atTop_mono r tendsto_id
  have c := (((a.comp b).pow 2).const_mul (361/2)).const_mul (800/399)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero,mul_zero] at c
  filter_upwards [eventually_gt_atTop (0:ℕ),c.eventually (gt_mem_nhds e)] with n hn d
  intro N h
  exact (exchangeCeiling n _ N hn (hn.trans_le (r n)) h).trans_lt d

end LightDeflection.Receiver
