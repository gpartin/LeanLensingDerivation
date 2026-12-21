import LightDeflection.Reciprocal
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanEinstein.Stage2
open scoped LeanEinstein.Stage2

def timeMean (p : Shot) (m N : ℕ) (s : ℝ) (f : ℕ → ℝ) :=
  (∑ k ∈ Finset.range (N+1), powerAt p m s k * f k) / weight p m N s

def countMean (p : Shot) (m N : ℕ) (s : ℝ) := timeMean p m N s (fun k => k)

def clockMean (p : Shot) (m N : ℕ) (s : ℝ) :=
  timeMean p m N s (fun k => clockChange p (p.station m) s 0 k)

/-- The average sample time and the clock correction use the very same weights. -/
theorem stampParts (p : Shot) (m N : ℕ) :
    ∀ᶠ s in 𝓝 (0:ℝ), stamp p m N s =
      (Wave.tick * (rad s (p.station m)/19)) * countMean p m N s + clockMean p m N s := by
  filter_upwards [clockSplit p (p.station m) 0 (by rw [p.rangeLaw]; omega)] with s h
  unfold stamp countMean clockMean timeMean
  rw [← mul_div_assoc, ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [h k (Nat.zero_le k)]
  ring

def across (D n : ℕ) (g : Shot → ℕ → ℕ → ℝ → ℝ) :=
  pitchStep n * (g (testShot D n) (2*n) (D*n) 0 - g (testShot D n) n (D*n) 0)

theorem legParts (D n : ℕ) :
    legTime D n = Wave.tick * (χref/19) * across D n countMean + across D n clockMean := by
  unfold legTime across
  dsimp only
  rw [(stampParts _ _ _).self_of_nhds,(stampParts _ _ _).self_of_nhds]
  simp only [rad,radius,zero_mul,sub_zero]
  ring

theorem betweenTimes (p : Shot) {m N : ℕ} (hm : 0 < m) (le : m ≤ N) :
    p.time m m ≤ stamp p m N 0 ∧ stamp p m N 0 ≤ p.time m N := by
  have w := passageFinite p hm le
  have pos := w.1.trans_le w.2
  rw [stamp,le_div_iff₀ pos,div_le_iff₀ pos]
  unfold weight
  rw [Finset.mul_sum,Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro k _
    rw [mul_comm]
    by_cases t : m ≤ k
    · exact mul_le_mul_of_nonneg_left (p.timeMono m t) (powerPositive _ _ _ _)
    · have z := packetCone p.a p.e p.F (depth p.j) environment.self_of_nhds.1 k (p.station m)
        (by rw [p.rangeLaw]; omega)
      have r : powerAt p m 0 k = 0 := by simp [powerAt,signalPower,z.1,z.2.2.1]
      rw [r,zero_mul,zero_mul]
  · apply Finset.sum_le_sum
    intro k hk
    rw [mul_comm (p.time m N)]
    exact mul_le_mul_of_nonneg_left (p.timeMono m (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
      (powerPositive _ _ _ _)

end LightDeflection.Receiver
