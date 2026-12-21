import LightDeflection.MatchTorque
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

theorem springDepth (n z k : ℕ) :
    springAt n z k = Dynamic.gain *
      (transC n (k+1) z * star (depthLap (axisC n (k+1)) z) -
       star (axisC n (k+1) z) * depthLap (transC n (k+1)) z) := by
  simp only [springAt,springTurn,planeHistory,spread,compress,Function.comp_apply,axisDepth,
    slabLap,transC,valueAt,axisC,depthLap]

def turnBond (a b : ℤ → ℂ) (i j : ℤ) :=
  star (a i) * b j - b i * star (a j)
def turnCut (a b : ℤ → ℂ) (z : ℤ) :=
  8*turnBond a b z (z-1) + turnBond a b z (z-2) + turnBond a b (z+1) (z-1)

theorem turnGreen (a b : ℤ → ℂ) (z : ℤ) :
    b z * star (depthLap a z) - star (a z) * depthLap b z =
      turnCut a b z - turnCut a b (z+1) := by
  unfold turnCut
  rw [show z+1-1=z by omega,show z+1-2=z-1 by omega,show z+1+1=z+2 by omega]
  simp only [depthLap,turnBond,star_sub,star_add,star_mul,star_ofNat]
  ring

def turnThrough (n k : ℕ) (z : ℤ) :=
  Dynamic.gain * turnCut (axisC n (k+1)) (transC n (k+1)) z

theorem turnDivergence (n z k : ℕ) :
    springAt n z k = turnThrough n k z - turnThrough n k (z+1) := by
  rw [springDepth,turnGreen,mul_sub]
  rfl

end LightDeflection.Receiver
