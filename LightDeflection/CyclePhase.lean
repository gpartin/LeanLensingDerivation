import LightDeflection.SupplyJoint
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def turnP := beta * star alpha

theorem turnUnit : unit turnP := by
  have a := reference_rotors.1
  have b := reference_rotors.2.1
  unfold unit turnP at *
  rw [star_mul,star_star]
  calc
    _ = (star alpha*alpha)*(star beta*beta) := by ring
    _ = 1 := by rw [a,b,one_mul]

theorem turnGenuine : turnP ≠ 1 := by
  intro h
  have e : beta = alpha := by
    calc
      beta = turnP * alpha := by rw [turnP,mul_assoc,show star alpha*alpha=1 from reference_rotors.1,mul_one]
      _ = _ := by rw [h,one_mul]
  exact rotorOrder.1.ne (congrArg Complex.re e)

theorem phaseRatio : beta * star turnP = alpha ∧ turnP * star beta = star alpha := by
  have b : star beta*beta = 1 := reference_rotors.2.1
  unfold turnP
  rw [star_mul,star_star]
  constructor
  · linear_combination alpha*b
  · linear_combination star alpha*b

theorem phaseNorm {z : ℂ} (h : unit z) : ‖z‖ = 1 := by
  have a := norm_unit h
  rw [Complex.normSq_eq_norm_sq] at a
  nlinarith [norm_nonneg z]

def slipC (n k : ℕ) (z : ℤ) := axisC n (k+1) z - alpha * axisC n k z
def slipP (n k : ℕ) (z : ℤ) := axisP n (k+1) z - beta * axisP n k z

def carriedArea (n k : ℕ) (z : ℤ) :=
  transC n (k+1) z * axisP n k z - axisC n k z * (star turnP * transP n (k+1) z)

def slipArea (n k : ℕ) (z : ℤ) :=
  transC n (k+1) z * slipP n k z - slipC n k z * transP n (k+1) z

theorem phaseArea (n k : ℕ) (z : ℤ) :
    mixArea n (k+1) (k+1) z - beta * carriedArea n k z = slipArea n k z := by
  unfold mixArea carriedArea slipArea slipC slipP
  linear_combination axisC n k z * transP n (k+1) z * phaseRatio.1

theorem phaseLap (n k : ℕ) (z : ℤ) :
    depthLap (mixArea n (k+1) (k+1)) z - beta * depthLap (carriedArea n k) z =
    depthLap (slipArea n k) z := by
  unfold depthLap
  simp_rw [← phaseArea]
  ring

end LightDeflection.Receiver
