import LightDeflection.CycleSum
import LightDeflection.CycleBound
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def cancelledPart (a b : ℝ) := (|a|+|b|-|a+b|)/2

def pairCap (r : ℕ → ℝ) (N : ℕ) :=
  (∑ k ∈ Finset.range N, |r k|) -
  ∑ k ∈ Finset.range (N-1), cancelledPart (r k) (r (k+1))

theorem pairCapBound (r : ℕ → ℝ) (N : ℕ) :
    |∑ k ∈ Finset.range N, r k| ≤ pairCap r N ∧
    pairCap r N ≤ ∑ k ∈ Finset.range N, |r k| := by
  constructor
  · cases N with
    | zero => simp [pairCap]
    | succ N =>
      have a (f : ℕ → ℝ) :
          (∑ k ∈ Finset.range N, (f k + f (k+1))) =
          2*(∑ k ∈ Finset.range (N+1), f k) - f 0 - f N := by
        rw [Finset.sum_add_distrib]
        linarith only [Finset.sum_range_succ f N,Finset.sum_range_succ' f N]
      have v := Finset.abs_sum_le_sum_abs (fun k => r k + r (k+1)) (Finset.range N)
      rw [a] at v
      simp only [pairCap,Nat.add_sub_cancel,cancelledPart,← Finset.sum_div,Finset.sum_sub_distrib]
      rw [a (fun k => |r k|)]
      rw [abs_le]
      constructor <;> linarith only [(abs_le.mp v).1,(abs_le.mp v).2,
        (abs_le.mp (le_refl |r 0|)).1,(abs_le.mp (le_refl |r 0|)).2,
        (abs_le.mp (le_refl |r N|)).1,(abs_le.mp (le_refl |r N|)).2]
  · exact sub_le_self _ (Finset.sum_nonneg fun k _ =>
      div_nonneg (sub_nonneg.mpr (abs_add_le ..)) (by norm_num))

end LightDeflection.Receiver
