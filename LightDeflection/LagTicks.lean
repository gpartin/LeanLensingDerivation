import LightDeflection.TailClock
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

theorem tickMoment (D n m N : ℕ) :
    let p := testShot D n
    (∑ k ∈ Finset.range (N+1), powerAt p m 0 k * (p.time m k - p.time m m)) =
      ∑ j ∈ Finset.range N, tickPart p m j * waiting p m N j := by
  intro p
  simp only [waiting,Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.range N)]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases h : m ≤ k
  · rw [← partialTicks p m N k h (Nat.le_of_lt_succ (Finset.mem_range.mp hk)),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    split <;> ring
  · have z : powerAt p m 0 k = 0 := silentPower D n m k (by omega)
    simp [z]

theorem lagTicks (D n m : ℕ) (hm : 0 < m) (le : m ≤ D*n) :
    lag D n m = pitchStep n * ∑ j ∈ Finset.range (D*n), clockTail (testShot D n) m (D*n) j := by
  let p := testShot D n
  have e := tickMoment D n m (D*n)
  change (∑ k ∈ Finset.range (D*n+1), powerAt p m 0 k * (p.time m k - p.time m m)) =
    ∑ j ∈ Finset.range (D*n), tickPart p m j * waiting p m (D*n) j at e
  have w := passageFinite p hm le
  have pos := (w.1.trans_le w.2).ne'
  change pitchStep n * (stamp p m (D*n) 0 - p.time m m) = _
  apply congrArg (pitchStep n * ·)
  simp only [clockTail,fraction,← mul_div_assoc,← Finset.sum_div]
  rw [← e]
  change (∑ k ∈ Finset.range (D*n+1), powerAt p m 0 k * p.time m k) / weight p m (D*n) 0 -
    p.time m m = (∑ k ∈ Finset.range (D*n+1), powerAt p m 0 k * (p.time m k - p.time m m)) /
      weight p m (D*n) 0
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  rw [sub_div,show (∑ k ∈ Finset.range (D*n+1), powerAt p m 0 k) = weight p m (D*n) 0 from rfl,
    mul_comm (weight p m (D*n) 0),mul_div_cancel_right₀ _ pos]

end LightDeflection.Receiver
