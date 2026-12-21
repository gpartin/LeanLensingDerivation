import LightDeflection.PayStation
import LightDeflection.PaySplit
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

theorem arrivalWork (n t : ℕ) (hn : 0 < n) (h : t+1 ≤ 2*n) :
    springTo n (2*(t+1)) (t+1) =
      dotR (leadC (testShot 76 n) (t+1)) (leadC (testShot 76 n) t) := by
  have a := (positiveEdge n t hn h).2.1
  have d := incomingSplit n (2*(t+1)) (t+1)
  have b : exportTo n (2*(t+1)) (t+1) = 0 :=
    Finset.sum_eq_zero fun k hk => noFarContact n _ k hn (Finset.mem_range.mp hk)
  rw [b,add_zero,show ((2*(t+1):ℕ):ℤ) = 2*((t+1:ℕ):ℤ) by omega] at d
  obtain ⟨u,v,w⟩ := beforeTip n t hn
  rw [springTo,← d,a,contactTerm,contrast,u,v,w,tipValue n (t+1) h,tipValue n t (by omega)]
  simp [dotR]

theorem paidFirst (n t : ℕ) (hn : 0 < n) (h : t+1 ≤ 2*n) :
    3/722 * Complex.normSq (leadC (testShot 76 n) t) ≤ springTo n (2*(t+1)) (t+1) ∧
    max 0 (takenTo n (2*(t+1)) (t+1)) < springTo n (2*(t+1)) (t+1) := by
  have a := arrivalWork n t hn h
  have b := (firstPositive n (t+1) hn (by omega)).2
  rw [← payPrefix _ _ _ hn (by omega)] at b
  refine ⟨by rw [a]; exact (tipPair _ _ (dominates _ _)).2,
    max_lt (by rw [a]; exact firstTurn _ _) (sub_pos.mp b)⟩

end LightDeflection.Receiver
