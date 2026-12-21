import LightDeflection.JointLimit
import LightDeflection.FloorInterior
import LightDeflection.PulseRules
import LightDeflection.LinkSquares
import LightDeflection.TwoPlanes
noncomputable section
namespace LightDeflection.Receiver
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000
open LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LightDeflection.EntranceTiming
open LightDeflection.PulseSpeed

def rep (z : ℤ) : CubicSite := ![0,z,0]

theorem repDepth (z : ℤ) : depth (rep z) = z := by simp [rep,depth]

def localStore (n k : ℕ) (z : ℤ) := Carrier.energy (planeHistory n) k (rep z)
def localSupply (n k : ℕ) (z : ℤ) := Carrier.exchange (planeHistory n) k (rep z)

theorem accounting (n k : ℕ) (z : ℤ) :
    localStore n (k+1) z - localStore n k z =
      localSupply n k z + (through n k z - through n k (z+1)) := by
  have d := divergence n k (rep z)
  rw [repDepth] at d
  rw [localStore,localStore,Carrier.balance (planeFree n),← d]
  simp only [localSupply,Carrier.flow,Carrier.amp,planeHistory,spread,Function.comp_apply,repDepth,
    pairFlow,valueAt]

def stack (f : ℤ → ℝ) (l : ℤ) (w : ℕ) := ∑ j ∈ Finset.range w, f (l+j)
def supply (n N : ℕ) (l : ℤ) (w : ℕ) :=
  ∑ k ∈ Finset.range N, stack (localSupply n k) l w

theorem stackLaw (n N : ℕ) (l : ℤ) (w : ℕ) :
    netCut n N (l+w) + stack (localStore n N) l w - supply n N l w =
      netCut n N l + stack (localStore n 0) l w := by
  have h (k : ℕ) : stack (localStore n (k+1)) l w - stack (localStore n k) l w =
      stack (localSupply n k) l w - (through n k (l+w) - through n k l) := by
    let f := fun j : ℕ => through n k (l+j)
    have e (j : ℕ) : localStore n (k+1) (l+j) - localStore n k (l+j) =
        localSupply n k (l+j) - (f (j+1)-f j) := by
      rw [accounting]
      simp only [f,Nat.cast_add,Nat.cast_one,add_assoc]
      ring
    unfold stack
    rw [← Finset.sum_sub_distrib]
    simp_rw [e]
    rw [Finset.sum_sub_distrib,Finset.sum_range_sub]
    simp [f]
  have t := Finset.sum_congr (show Finset.range N = Finset.range N from rfl) (fun k _ => h k)
  rw [Finset.sum_range_sub (fun k => stack (localStore n k) l w),Finset.sum_sub_distrib,Finset.sum_sub_distrib] at t
  unfold netCut supply
  linarith only [t]

end LightDeflection.Receiver
