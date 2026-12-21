import LightDeflection.PayExterior
import LightDeflection.PayTail
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def tailExterior (n m N : ℕ) :=
  ∑ j ∈ Finset.range (extent N (2*m)), tailBalance n (2*m+j) m N

theorem oneLayer (n m N : ℕ) (hn : 0 < n) (hm : 0 < m) (h : m ≤ N) :
    (∑ j ∈ Finset.range (extent N (2*m)), motionAt n (2*m+j) m) =
      361/2 * linePower n m m := by
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by unfold extent; omega)),
    Nat.add_zero,firstMotion _ _ hn hm]
  intro j _ hj
  exact stillMotion n _ _ hn (by omega)

theorem tailRegion (n m N : ℕ) (hn : 0 < n) (hm : 0 < m) (h : m ≤ N) :
    tailExterior n m N = exteriorMotion n (2*m) N - 361/2 * linePower n m m := by
  simp_rw [tailExterior,signedInterval n _ m N h,Finset.sum_sub_distrib,oneLayer n m N hn hm h]
  rfl

theorem uniformLoss (n m N : ℕ) (hn : 0 < n) (hm : 0 < m) (r : m ≤ 2*n) (h : m ≤ N) :
    - contactAllowance m < tailExterior n m N ∧
    tailBalance n (2*m) m N ≤ tailExterior n m N := by
  rw [tailRegion n m N hn hm h,signedInterval _ _ _ _ h,firstMotion _ _ hn hm]
  have a := (firstPositive n N hn (by omega)).2.trans_le (frontRetained n m N h)
  have e : motionAt n (2*m) N ≤ exteriorMotion n (2*m) N := by
    let f := fun j : ℕ => motionAt n (2*m+j) N
    have g : 0 ∈ Finset.range (extent N (2*m)) := Finset.mem_range.mpr (by unfold extent; omega)
    have b := Finset.single_le_sum (f:=f) (fun j _ => motionPos n (2*m+j) N) g
    change f 0 ≤ ∑ j ∈ Finset.range (extent N (2*m)), f j
    exact b
  unfold contactAllowance
  exact ⟨by linarith only [a,firstSmall n m hm r],by linarith only [e]⟩

theorem noFixedDeficit (m : ℕ → ℕ) (r : ∀ n, n ≤ m n ∧ m n ≤ 2*n)
    {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ n in atTop, ∀ N ≥ m n,
      -ε < tailBalance n (2*m n) (m n) N ∧ -ε < tailExterior n (m n) N := by
  have a := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/20)
    (by norm_num : (1:ℝ)/20 < 1)
  have b : Tendsto m atTop atTop := tendsto_atTop_mono (fun n => (r n).1) tendsto_id
  have c := ((a.comp b).pow 2).const_mul (361/2)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at c
  filter_upwards [eventually_gt_atTop (0:ℕ),c.eventually (gt_mem_nhds e)] with n hn d
  intro N h
  have u := hn.trans_le (r n).1
  have l : contactAllowance (m n) < ε := d
  exact ⟨(neg_lt_neg l).trans_le (tailLoss n _ N hn u (r n).2 h),
    (neg_lt_neg l).trans (uniformLoss n _ N hn u (r n).2 h).1⟩

end LightDeflection.Receiver
