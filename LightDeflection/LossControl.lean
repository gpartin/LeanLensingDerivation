import LightDeflection.ExchangeWork
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

def stripCost (D n k : ℕ) :=
  ∑ r ∈ Finset.range (2*n), exchangeCost (testShot D n).run k (axisCell (2*n+r))

theorem singleLoss (D n k : ℕ) :
    loss D n k ≤ |convertedAt D n k| ∧ |convertedAt D n k| ≤ stripCost D n k := by
  constructor
  · exact max_le (abs_nonneg _) (neg_le_abs _)
  · unfold convertedAt stripCost
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => workBound ..)

theorem totalLoss (D n N : ℕ) :
    (∑ k ∈ Finset.range N, loss D n k) ≤ ∑ k ∈ Finset.range N, stripCost D n k :=
  Finset.sum_le_sum fun k _ => (singleLoss D n k).1.trans (singleLoss D n k).2

def endCost (q : History) (N : ℕ) (i : CubicSite) :=
  (∑ k ∈ Finset.range N, (|shiftWork q k i| + |areaWork q k i|)) +
    |reserve q N i - reserve q 0 i|

theorem signedCost (q : History) (N : ℕ) (i : CubicSite) :
    |∑ k ∈ Finset.range N, Carrier.exchange q k i| ≤ endCost q N i := by
  rw [conversionSum]
  exact (abs_sub _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun _ _ => abs_add_le _ _)) (le_refl _))

def netCost (D n N : ℕ) :=
  ∑ r ∈ Finset.range (2*n), endCost (testShot D n).run N (axisCell (2*n+r))

theorem cancelled (D n N : ℕ) :
    |∑ k ∈ Finset.range N, convertedAt D n k| ≤ netCost D n N := by
  unfold convertedAt netCost
  rw [Finset.sum_comm]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => signedCost ..)

end LightDeflection.Receiver
