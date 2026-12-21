import LightDeflection.MatchTrace
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def springScore (n m N : ℕ) :=
  ∑ k ∈ Finset.Ico (m+1) N, picked (fromSpring n (2*m)) n k (2*m)
def returnScore (n m N : ℕ) :=
  ∑ k ∈ Finset.Ico (m+1) N, picked (fromReturn n (2*m)) n k (2*m)

theorem forceTrace (n m N : ℕ) (hn : 0 < n) (hm : 0 < m) :
    springScore n m N + returnScore n m N = radius0 * lateTrace n m N := by
  rw [springScore,returnScore,← Finset.sum_add_distrib,lateTrace,Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => readFlux n m k hn hm

theorem signedWork (n m N : ℕ) (hn : 0 < n) (hm : 2 ≤ m) (h : m < N) :
    radius0 * integralOn residualWork n (2*m) N =
      radius0 * (centerFlow n (2*m) N - traceOffsets n m N) -
      (springScore n m N + returnScore n m N) := by
  have a := outerBalance n (2*m) N hn (by omega)
  rw [phaseFormula _ _ _ hn (by omega),
    show ((2*m:ℕ):ℤ) = 2*(m:ℤ) by omega] at a
  rw [forceTrace _ _ _ hn (by omega),traceSplit _ _ _ hn h,a,centerFlow,traceOffsets]
  ring

def signTarget (n m N : ℕ) :=
  radius0 * (max 0 (other n N (2*m)) - traceOffsets n m N)

theorem exactDirection (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (r : m ≤ 2*n) :
    passes 76 n (2*m) ↔ signTarget n m (76*n) <
        springScore n m (76*n) + returnScore n m (76*n) := by
  rw [signTarget,forceTrace _ _ _ hn hm,traceSplit _ _ _ hn (by omega),
    mul_lt_mul_iff_right₀ reference_data.1,traceOffsets,passes,directSum]
  rw [max_def]
  split <;> constructor
  all_goals
    intro h
    first | constructor <;> linarith | rcases h with ⟨_,_⟩; linarith

end LightDeflection.Receiver
