import LightDeflection.RampTest
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

theorem singleDrive {z : ℂ} (u : unit z) (f : ℕ → ℂ) (m k : ℕ) :
    ‖f k‖ ≤ later z f m k + later z f m (k+1) := by
  have e : ‖z‖ = 1 := by
    have d := norm_unit u
    rw [Complex.normSq_eq_norm_sq] at d
    nlinarith [norm_nonneg z]
  have a := norm_sub_le (track z f (k+1) - track z f m) (track z f k - track z f m)
  have v : track z f (k+1) - track z f m - (track z f k - track z f m) =
      (star z)^(k+1)*f k := by
    unfold track
    rw [Finset.sum_range_succ]
    ring
  rw [v,norm_mul,norm_pow,norm_star,e,one_pow,one_mul] at a
  unfold later remainder
  linarith only [a,norm_nonneg (track (star z) f k-track (star z) f m),
    norm_nonneg (track (star z) f (k+1)-track (star z) f m)]

def kickSize (p : Shot) (m k : ℕ) :=
  ‖chiDrive (p.run (k+1)) (p.station m)‖ + ‖psiDrive (p.run (k+1)) (p.station m)‖

theorem stepKick (p : Shot) (m k : ℕ) :
    kickSize p m k ^ 2 ≤ 2*((p.tailScore m k)^2 + (p.tailScore m (k+1))^2) := by
  have u : kickSize p m k ≤ p.tailScore m k + p.tailScore m (k+1) := by
    have a := singleDrive reference_rotors.1
      (fun j => chiDrive (p.run (j+1)) (p.station m)) m k
    have b := singleDrive reference_rotors.2.1
      (fun j => psiDrive (p.run (j+1)) (p.station m)) m k
    have c := add_le_add a b
    rw [add_add_add_comm] at c
    exact c
  have pos : 0 ≤ kickSize p m k := by unfold kickSize; positivity
  nlinarith only [pow_le_pow_left₀ pos u 2,sq_nonneg (p.tailScore m k - p.tailScore m (k+1))]

theorem atSeed (p : Shot) (m : ℕ) : p.tailScore m m = 0 := by
  simp [Shot.tailScore,wakeAt,later,remainder]

end LightDeflection.Receiver
