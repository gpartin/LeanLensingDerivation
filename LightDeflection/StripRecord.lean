import LightDeflection.FluxStep
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

/-- Transverse carrier budget per cell of a plane. Count one depth
representative per parallel layer in the instrumented strip. -/
def held (D n k : ℕ) := ∑ r ∈ Finset.range (2*n),
  Carrier.energy (testShot D n).run k (axisCell (2*n+r))

def convertedAt (D n k : ℕ) := ∑ r ∈ Finset.range (2*n),
  Carrier.exchange (testShot D n).run k (axisCell (2*n+r))

theorem stripStep (D n k : ℕ) (hk : k < D*n) :
    held D n (k+1) - held D n k =
    convertedAt D n k + (through n k (2*n) - through n k (4*n)) := by
  let f := fun r : ℕ => through n k ((2*n+r:ℕ):ℤ)
  have step (r : ℕ) (hr : r ∈ Finset.range (2*n)) :
      Carrier.energy (testShot D n).run (k+1) (axisCell (2*n+r)) -
      Carrier.energy (testShot D n).run k (axisCell (2*n+r)) =
      Carrier.exchange (testShot D n).run k (axisCell (2*n+r)) -
        (f (r+1)-f r) := by
    have := Finset.mem_range.mp hr
    rw [fluxStep D n k (2*n+r) hk (by omega)]
    simp only [f,Nat.cast_add,Nat.cast_one,add_assoc]
    ring_nf
  unfold held
  rw [← Finset.sum_sub_distrib,Finset.sum_congr rfl step,Finset.sum_sub_distrib,
    Finset.sum_range_sub]
  change convertedAt D n k - (f (2*n) - f 0) = _
  simp only [f,Nat.add_zero,show 2*n+2*n=4*n by omega]
  push_cast
  ring_nf

theorem stripRecord (D n N : ℕ) (h : N ≤ D*n) :
    (∑ k ∈ Finset.range N, through n k (4*n)) =
      (∑ k ∈ Finset.range N, through n k (2*n)) +
      (∑ k ∈ Finset.range N, convertedAt D n k) -
      (held D n N - held D n 0) := by
  have u := Finset.sum_congr (show Finset.range N = Finset.range N from rfl)
    (fun k hk => stripStep D n k ((Finset.mem_range.mp hk).trans_le h))
  rw [Finset.sum_range_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib] at u
  linarith only [u]

end LightDeflection.Receiver
