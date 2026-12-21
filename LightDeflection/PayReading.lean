import LightDeflection.PayStation
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def pairOffset (n z k : ℕ) :=
  361/2 * (Complex.normSq (transC n (k+1) z + transC n k z) +
    Complex.normSq (transP n (k+1) z + transP n k z))

theorem pairedReading (n m k : ℕ) :
    motionAt n (2*m) (k+1) + pairOffset n (2*m) (k+1) =
      361 * (linePower n m k + linePower n m (k+1)) := by
  have e (a b c d : ℂ) :
      Dynamic.kinetic a b + Dynamic.kinetic c d +
      361/2 * (Complex.normSq (b+a) + Complex.normSq (d+c)) =
      361 * (Complex.normSq a + Complex.normSq c + (Complex.normSq b + Complex.normSq d)) := by
    unfold Dynamic.kinetic
    linear_combination 361/2 * (pairNormSum a b) + 361/2 * (pairNormSum c d)
  rw [motionAt,pairOffset,show ((2*m:ℕ):ℤ) = 2*(m:ℤ) by omega]
  exact e _ _ _ _

def movingSum (n m N : ℕ) :=
  ∑ k ∈ Finset.Ico (m+1) N, (springTo n (2*m) (k+1) - takenTo n (2*m) (k+1))

def offsetSum (n m N : ℕ) :=
  (∑ k ∈ Finset.Ico (m+1) N, pairOffset n (2*m) (k+1)) +
    361 * (linePower n m (m+1) + linePower n m N)

theorem lateSplit (n m N : ℕ) (hn : 0 < n) (hm : 0 < m) (h : m < N) :
    movingSum n m N + offsetSum n m N =
      722 * ∑ k ∈ Finset.Ico (m+1) (N+1), linePower n m k := by
  have e := Finset.sum_congr (show Finset.Ico (m+1) N = Finset.Ico (m+1) N from rfl)
    (fun k _ => pairedReading n m k)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib] at e
  have t := Finset.sum_Ico_sub (linePower n m) (show m+1 ≤ N from h)
  rw [Finset.sum_sub_distrib] at t
  simp_rw [movingSum,payPrefix n (2*m) _ hn (by omega)]
  rw [offsetSum,Finset.sum_Ico_succ_top h]
  linarith only [e,t]

theorem motionReading (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (r : m ≤ 2*n) :
    pitchStep n * movingSum n m (76*n) ≤ 722 * afterAt 76 n m := by
  have a (j : ℕ) : 0 ≤ linePower n m j :=
    add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have e : 0 ≤ offsetSum n m (76*n) := by
    apply add_nonneg
    · exact Finset.sum_nonneg fun _ _ => mul_nonneg (by norm_num)
        (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
    · exact mul_nonneg (by norm_num) (add_nonneg (a _) (a _))
  rw [afterAt,mul_left_comm,← lateSplit n m _ hn hm (by omega)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right e)
    (by unfold pitchStep PulseSpeed.mesh; positivity)

end LightDeflection.Receiver
