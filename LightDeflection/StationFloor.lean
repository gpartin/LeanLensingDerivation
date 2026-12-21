import LightDeflection.LossControl
import LightDeflection.CutReading
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

def debit (D n N : ℕ) :=
  min (netCost D n N)
    (∑ k ∈ Finset.range N, loss D n k)

def guaranteed (D n N : ℕ) :=
  netCut n N (2*n) - debit D n N - held D n N

theorem lowerExit (D n N : ℕ) (hn : 2 ≤ n) (h : N ≤ D*n) :
    guaranteed D n N ≤ netCut n N (4*n) := by
  have a := (stripBounds D n N hn h).1
  have c := (abs_le.mp (cancelled D n N)).1
  have e := stripRecord D n N h
  rw [initialQuiet D n hn] at e
  unfold guaranteed debit netCut
  rcases le_total (netCost D n N) (∑ k ∈ Finset.range N, loss D n k) with s|s
  · rw [min_eq_left s]
    linarith only [c,e]
  · rw [min_eq_right s]
    exact a

def floorAt (D n m : ℕ) (p t : ℝ) :=
  pitchStep n * certified n (D*n) (2*m) p t

def nearFloor (D n : ℕ) (t : ℝ) :=
  floorAt D n n (netCut n (D*n) (2*n)) t

def farFloor (D n : ℕ) (t : ℝ) :=
  floorAt D n (2*n) (guaranteed D n (D*n)) t

theorem bothFloors (D n : ℕ) (hn : 2 ≤ n) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    nearFloor D n u ≤ collectedAt D n n ∧ farFloor D n v ≤ collectedAt D n (2*n) := by
  refine ⟨certRead D n n (by omega) _ u hu le_rfl,certRead D n (2*n) le_rfl _ v hv ?_⟩
  rw [show 2*((2*n:ℕ):ℤ) = 4*(n:ℤ) by omega]
  exact lowerExit D n _ hn le_rfl

end LightDeflection.Receiver
