import LightDeflection.CycleWindow
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def centerFlow (n z N : ℕ) := outerHold n z N - phaseReturn n z N
def centerMargin (n z N : ℕ) := centerFlow n z N - max 0 (other n N z)

theorem flowWindow (n z N : ℕ) (hn : 0 < n) (hz : 2 < z) :
    |netCut n N z - centerFlow n z N| ≤ cycleCost n z N ∧
    |smallerFlow n z N - centerMargin n z N| ≤ cycleCost n z N := by
  rw [outerBalance n z N hn hz,twoFlows n z N hn hz,
    ← trimWork n z N (by omega),centerMargin,centerFlow]
  have v := abs_le.mp (cycleWindow n z N hn hz)
  constructor <;> rw [abs_le] <;> constructor <;> linarith only [v.1,v.2]

theorem forceSigns (n m : ℕ) (hn : 0 < n) (hm : 2 ≤ m)
    (h : cycleCost n (2*m) (76*n) < centerMargin n (2*m) (76*n)) :
    passes 76 n (2*m) := by
  have a := (abs_le.mp (flowWindow n (2*m) (76*n) hn (by omega)).2).1
  have b : 0 < smallerFlow n (2*m) (76*n) := by linarith only [a,h]
  exact lt_min_iff.mp b

def protectedTrace (n m N : ℕ) :=
  max (forcedTrace n m N)
    (|centerFlow n (2*m) N - traceOffsets n m N| - cycleCost n (2*m) N)

theorem sharpenTrace (n m N : ℕ) (hn : 0 < n) (hm : 2 ≤ m) (h : m < N) :
    protectedTrace n m N ≤ |lateTrace n m N| := by
  have a := (flowWindow n (2*m) N hn (by omega)).1
  rw [show ((2*m:ℕ):ℤ) = 2*(m:ℤ) by omega,abs_sub_comm] at a
  refine max_le (forcedBound n m N hn hm h) ?_
  have t : centerFlow n (2*m) N - traceOffsets n m N =
      centerFlow n (2*m) N - netCut n N (2*m) + lateTrace n m N := by
    rw [traceOffsets,traceSplit n m N hn h]
    ring
  rw [t]
  linarith only [a,abs_add_le (centerFlow n (2*m) N - netCut n N (2*m)) (lateTrace n m N)]

end LightDeflection.Receiver
