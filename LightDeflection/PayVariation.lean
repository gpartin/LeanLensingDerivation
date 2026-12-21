import LightDeflection.PayReading
import LightDeflection.PayWindow
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def imbalance (n m k : ℕ) := |springPay n k (2*m) + siteWork n k (2*m)|
def activeWork (n m N : ℕ) := ∑ k ∈ Finset.Ico m N, imbalance n m k

theorem oneChange (n m k : ℕ) :
    imbalance n m k ≤ motionAt n (2*m) (k+1) + motionAt n (2*m) k := by
  rw [imbalance,← paidStep]
  have a := abs_sub_le (motionAt n (2*m) (k+1)) 0 (motionAt n (2*m) k)
  rw [sub_zero,zero_sub,abs_neg,abs_of_nonneg (motionPos ..),abs_of_nonneg (motionPos ..)] at a
  exact a

theorem changeTotal (n m N : ℕ) (hn : 0 < n) (hm : 0 < m) (h : m ≤ N) :
    activeWork n m N ≤ 2 * (∑ k ∈ Finset.Ico m N, motionAt n (2*m) (k+1)) +
      361/2 * linePower n m m := by
  have a := Finset.sum_le_sum (s:= Finset.Ico m N) (fun k _ => oneChange n m k)
  rw [Finset.sum_add_distrib] at a
  have b := Finset.sum_Ico_sub (motionAt n (2*m)) h
  rw [Finset.sum_sub_distrib,firstMotion _ _ hn hm] at b
  unfold activeWork
  linarith only [a,b,motionPos n (2*m) N]

theorem totalAllowance (n m N : ℕ) (hn : 0 < n) (hm : 0 < m) (h : m < N) :
    activeWork n m N ≤ 1444 * ((∑ k ∈ Finset.Ico (m+1) (N+1), linePower n m k) +
      linePower n m m) := by
  have a := changeTotal n m N hn hm h.le
  have e₁ : (∑ k ∈ Finset.Ico m N, motionAt n (2*m) (k+1)) =
      motionAt n (2*m) (m+1) + ∑ k ∈ Finset.Ico (m+1) N, motionAt n (2*m) (k+1) := by
    rw [Finset.sum_Ico_eq_sub _ h.le,Finset.sum_Ico_eq_sub _ h,Finset.sum_range_succ]
    ring
  rw [e₁] at a
  have b := lateSplit n m N hn hm h
  simp_rw [movingSum,payPrefix n (2*m) _ hn (by omega)] at b
  have p (k : ℕ) : 0 ≤ linePower n m k :=
    add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have t (k : ℕ) : 0 ≤ pairOffset n (2*m) k :=
    mul_nonneg (by norm_num) (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
  have e := pairedReading n m m
  have g : 0 ≤ ∑ k ∈ Finset.Ico (m+1) N, pairOffset n (2*m) (k+1) :=
    Finset.sum_nonneg fun _ _ => t _
  unfold offsetSum at b
  linarith only [a,b,e,g,t (m+1),p m,p N]

end LightDeflection.Receiver
