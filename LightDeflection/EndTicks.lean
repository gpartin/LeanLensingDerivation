import LightDeflection.RecordBounds
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

theorem spentTick (p : Shot) (m N j : ℕ) (h : N ≤ m+j) : clockTail p m N j = 0 := by
  have u : waiting p m N j = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have e := Finset.mem_range.mp hk
    exact ite_eq_right (by omega : ¬ m+j < k)
  rw [clockTail,fraction,u,zero_div,mul_zero]

theorem nonnegativeTick (p : Shot) (m N j : ℕ) : 0 ≤ clockTail p m N j :=
  mul_nonneg (sub_nonneg.mpr (p.timeMono m (Nat.le_succ _)))
    (div_nonneg (waitingBounds p m N j).1
      (Finset.sum_nonneg fun k _ => powerPositive p m k 0))

theorem farEnds (n j : ℕ) (h : 74*n ≤ j) :
    tickDiff n j = -clockTail (testShot 76 n) n (76*n) j := by
  simp only [tickDiff,spentTick _ (2*n) (76*n) j (by omega),zero_sub]

theorem bothEnd (n j : ℕ) (h : 75*n ≤ j) : tickDiff n j = 0 := by
  rw [farEnds n j (by omega),spentTick _ _ _ _ (by omega),neg_zero]

theorem missingFar (n j : ℕ) (h : 74*n ≤ j) :
    max 0 (-tickDiff n j) = clockTail (testShot 76 n) n (76*n) j := by
  rw [farEnds n j h,neg_neg,max_eq_right (nonnegativeTick ..)]

def nearEnd (n : ℕ) :=
  pitchStep n * ∑ j ∈ Finset.Ico (74*n) (75*n), clockTail (testShot 76 n) n (76*n) j

theorem exactAdverse (n : ℕ) :
    adverse n = pitchStep n * (∑ j ∈ Finset.range (74*n), max 0 (-tickDiff n j)) +
      nearEnd n := by
  have a : (∑ j ∈ Finset.Ico (75*n) (76*n), max 0 (-tickDiff n j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [bothEnd n j (Finset.mem_Ico.mp hj).1]
  have b := Finset.sum_congr (show Finset.Ico (74*n) (75*n) = Finset.Ico (74*n) (75*n) from rfl)
    (fun j hj => missingFar n j (Finset.mem_Ico.mp hj).1)
  rw [Finset.sum_Ico_eq_sub _ (by omega : 75*n ≤ 76*n)] at a
  rw [Finset.sum_Ico_eq_sub _ (by omega : 74*n ≤ 75*n)] at b
  rw [adverse,nearEnd,← b,sub_eq_zero.mp a]
  ring

end LightDeflection.Receiver
