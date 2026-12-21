import LightDeflection.TimedPassage
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def tickPart (p : Shot) (m j : ℕ) :=
  p.time m (m+j+1) - p.time m (m+j)

def waiting (p : Shot) (m N j : ℕ) :=
  ∑ k ∈ Finset.range (N+1), if m+j < k then powerAt p m 0 k else 0

def fraction (p : Shot) (m N j : ℕ) := waiting p m N j / weight p m N 0

def clockTail (p : Shot) (m N j : ℕ) := tickPart p m j * fraction p m N j

theorem tickExact (p : Shot) (m j : ℕ) :
    tickPart p m j = Wave.tick * tickRate p.run (m+j+1) (p.station m) := by
  unfold tickPart Shot.time watch
  rw [Finset.sum_range_succ]
  ring

theorem waitingBounds (p : Shot) (m N j : ℕ) :
    0 ≤ waiting p m N j ∧ waiting p m N j ≤ weight p m N 0 := by
  constructor
  · apply Finset.sum_nonneg
    intro k _
    split
    · exact powerPositive ..
    · exact le_rfl
  · apply Finset.sum_le_sum
    intro k _
    split
    · exact le_rfl
    · exact powerPositive ..

theorem partialTicks (p : Shot) (m N k : ℕ) (lo : m ≤ k) (hi : k ≤ N) :
    (∑ j ∈ Finset.range N, if m+j < k then tickPart p m j else 0) =
      p.time m k - p.time m m := by
  have e : (Finset.range N).filter (fun j => m+j < k) = Finset.range (k-m) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [← Finset.sum_filter,e]
  let g := fun j => p.time m (m+j)
  have a := Finset.sum_range_sub g (k-m)
  simp only [g, Nat.add_sub_of_le lo,Nat.add_zero,← Nat.add_assoc] at a
  exact a

end LightDeflection.Receiver
