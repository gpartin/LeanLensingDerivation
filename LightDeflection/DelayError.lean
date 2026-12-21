import LightDeflection.LagTicks
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

theorem fractionBounds (p : Shot) {m N : ℕ} (hm : 0 < m) (le : m ≤ N) (j : ℕ) :
    0 ≤ fraction p m N j ∧ fraction p m N j ≤ 1 := by
  have w := passageFinite p hm le
  have pos := w.1.trans_le w.2
  exact ⟨div_nonneg (waitingBounds p m N j).1 pos.le,
    (div_le_one pos).mpr (waitingBounds p m N j).2⟩

def tickDiff (n j : ℕ) :=
  let p := testShot 76 n
  clockTail p (2*n) (76*n) j - clockTail p n (76*n) j

def tickError (n j : ℕ) :=
  let p := testShot 76 n
  |tickPart p (2*n) j - tickPart p n j| * fraction p (2*n) (76*n) j +
    tickPart p n j * |fraction p (2*n) (76*n) j - fraction p n (76*n) j|

theorem oneError (n j : ℕ) (hn : 0 < n) : |tickDiff n j| ≤ tickError n j := by
  have v := (fractionBounds (testShot 76 n) (m:=2*n) (N:=76*n) (by omega) (by omega) j).1
  have t : 0 ≤ tickPart (testShot 76 n) n j := sub_nonneg.mpr
    ((testShot 76 n).timeMono n (Nat.le_succ _))
  have b (a b c d : ℝ) (hc : 0 ≤ c) (hb : 0 ≤ b) :
      |a*c-b*d| ≤ |a-b| * c + b*|c-d| := by
    calc
      _ = |(a-b)*c + b*(c-d)| := by congr 1; ring
      _ ≤ _ := by
        simpa only [abs_mul,abs_of_nonneg hc,abs_of_nonneg hb] using
          abs_add_le ((a-b)*c) (b*(c-d))
  exact b _ _ _ _ v t

theorem tickDifference (n : ℕ) (hn : 0 < n) :
    lag 76 n (2*n) - lag 76 n n =
      pitchStep n * ∑ j ∈ Finset.range (76*n), tickDiff n j := by
  rw [lagTicks 76 n _ (by omega) (by omega),lagTicks 76 n _ hn (by omega),← mul_sub,
    ← Finset.sum_sub_distrib]
  rfl

end LightDeflection.Receiver
