import LightDeflection.CycleResidual
import LightDeflection.CycleMatter
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def advancePair (n k z : ℕ) :=
  (dotR (stiffC n k k z) (transC n (k+1) z) +
   dotR (stiffP n k k z) (star turnP * transP n (k+1) z))/2

def retreatPair (n k z : ℕ) :=
  (dotR (carryC n k z) (transC n k z) + dotR (carryP n k z) (transP n k z))/2

def phasePass (n k : ℕ) := skewCut (mixArea n k k) (carriedArea n k)

theorem phaseSwap (n k z : ℕ) :
    retreatPair n k z - advancePair n k z = phasePass n k z - phasePass n k (z+1) := by
  unfold phasePass
  rw [← depthGreen]
  unfold retreatPair advancePair carryC carryP stiffC stiffP
  generalize depthLap (carriedArea n k) z = g
  generalize depthLap (mixArea n k k) z = f
  simp [carriedArea,mixArea,dotR,Complex.mul_re,Complex.mul_im]
  ring

theorem phaseDot (q u v : ℂ) (h : unit q) : dotR (q*u) (q*v) = dotR u v := by
  unfold dotR
  rw [star_mul,show q*u*(star v * star q) = (star q*q)*(u*star v) by ring,
    show star q*q = 1 from h,one_mul]

theorem depart (n k z : ℕ) :
    (dotR (stiffC n (k+1) (k+1) z) (transC n k z) +
      dotR (stiffP n (k+1) (k+1) z) (turnP * transP n k z))/2 =
      residualWork n k z + retreatPair n k z := by
  have s (a b c : ℂ) : dotR (a-b) c = dotR a c - dotR b c := by simp [dotR,sub_mul]
  rw [residualWork,defectC,defectP,s,s,phaseDot _ _ _ turnUnit,retreatPair]
  ring

def phaseSaved (n k z : ℕ) := advancePair n k z -
  phaseEnd turnP (transP n k z) (transP n (k+1) z)

theorem phaseStep (n k z : ℕ) :
    siteWork n k z = residualWork n k z +
       (phasePass n k z - phasePass n k (z+1)) - (phaseSaved n (k+1) z - phaseSaved n k z) := by
  rw [rawFlux turnP,depart,← phaseSwap,phaseSaved,phaseSaved]
  unfold advancePair
  ring

end LightDeflection.Receiver
