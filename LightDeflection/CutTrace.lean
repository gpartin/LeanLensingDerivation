import LightDeflection.StripBound
import LightDeflection.LateWeight
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

def edgeTerm (u v a b : ℂ) :=
  (dotR b u + dotR v a)/2 +
    (Complex.normSq a + Complex.normSq b - Complex.normSq u - Complex.normSq v)/4

theorem cutIdentity (u v w a b c : ℂ) :
    Carrier.flux u v w a b c =
      dotR v (a-c) + (edgeTerm v w b c - edgeTerm u v a b) := by
  simp [edgeTerm,Carrier.flux,dotR,Complex.mul_re]
  ring

def edgeAt (n k : ℕ) (z y : ℤ) :=
  edgeTerm (valueAt n k z) (valueAt n (k+1) z) (valueAt n k y) (valueAt n (k+1) y)

def boundary (n k : ℕ) (z : ℤ) :=
  8*edgeAt n k z (z-1) + edgeAt n k z (z-2)

def behind (n k : ℕ) (z : ℤ) :=
  8*(valueAt n k (z-1)-valueAt n (k+2) (z-1)) +
    (valueAt n k (z-2)-valueAt n (k+2) (z-2))

def direct (n k : ℕ) (z : ℤ) :=
  dotR (valueAt n (k+1) z) (behind n k z)

def skipFlow (n k : ℕ) (z : ℤ) := pairFlow n k (z+1) (z-1)

theorem separate (n k : ℕ) (z : ℤ) :
    through n k z = direct n k z + skipFlow n k z +
      (boundary n (k+1) z - boundary n k z) := by
  unfold through skipFlow pairFlow
  rw [cutIdentity,cutIdentity]
  simp [boundary,edgeAt,direct,behind,dotR,Complex.mul_re]
  ring

def netCut (n N : ℕ) (z : ℤ) := ∑ k ∈ Finset.range N, through n k z

def other (n N : ℕ) (z : ℤ) :=
  (∑ k ∈ Finset.range N, skipFlow n k z) + (boundary n N z - boundary n 0 z)

theorem directSum (n N : ℕ) (z : ℤ) :
    (∑ k ∈ Finset.range N, direct n k z) = netCut n N z - other n N z := by
  have e := Finset.sum_congr (show Finset.range N = Finset.range N from rfl)
    (fun k _ => separate n k z)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_range_sub (fun k => boundary n k z)] at e
  unfold netCut other
  linarith only [e]

end LightDeflection.Receiver
