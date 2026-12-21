import LightDeflection.SupplyField
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def edgeSkew (a b : ℤ → ℂ) (i j : ℤ) :=
  (dotR (a j) (b i) - dotR (b j) (a i))/361

def skewCut (a b : ℤ → ℂ) (z : ℤ) :=
  8*edgeSkew a b z (z-1) + edgeSkew a b z (z-2) + edgeSkew a b (z+1) (z-1)

theorem depthGreen (a b : ℤ → ℂ) (z : ℤ) :
    dotR (depthLap b z) (a z)/361 - dotR (depthLap a z) (b z)/361 =
      skewCut a b z - skewCut a b (z+1) := by
  unfold skewCut
  rw [show z+1-1=z by omega,show z+1-2=z-1 by omega,show z+1+1=z+2 by omega]
  simp [depthLap,edgeSkew,dotR,Complex.mul_re]
  ring

def bondPass (n k : ℕ) := skewCut (mixArea n k k) (mixArea n k (k+1))

theorem swapPair (n k z : ℕ) :
    actionPair n k (k+1) k z - actionPair n k k (k+1) z =
      bondPass n k z - bondPass n k (z+1) := by
  have s (a b : ℂ) : dotR a b = dotR b a := by simp [dotR,Complex.mul_re]; ring
  rw [pairForm,pairForm,s (transC n (k+1) z),s (transP n (k+1) z)]
  unfold bondPass
  linarith only [depthGreen (mixArea n k k) (mixArea n k (k+1)) z]

end LightDeflection.Receiver
