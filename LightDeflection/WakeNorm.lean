import LightDeflection.WakeImpulse
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

theorem driveSquare {z : ℂ} {u f : ℕ → ℂ} (hz : unit z) (h : driven z u f) (k : ℕ) :
    ‖f k‖^2 ≤ 4 * (‖u (k+2)‖^2 + 2*‖u (k+1)‖^2 + ‖u k‖^2) := by
  have z1 : ‖z‖ = 1 := by
    have e := norm_unit hz
    rw [Complex.normSq_eq_norm_sq] at e
    nlinarith [norm_nonneg z]
  have z2 := norm_add_le z (star z)
  rw [norm_star,z1] at z2
  have b : ‖f k‖ ≤ ‖u (k+2)‖ + 2*‖u (k+1)‖ + ‖u k‖ := by
    calc
      _ = ‖u (k+2) - (z+star z)*u (k+1) + u k‖ := by rw [h.2.2]; ring_nf
      _ ≤ _ := by
        apply (norm_add_le _ _).trans
        refine add_le_add ?_ le_rfl
        apply (norm_sub_le _ _).trans
        rw [norm_mul]
        gcongr
        linarith only [z2]
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) b 2,
    sq_nonneg (‖u (k+2)‖-‖u k‖),sq_nonneg (‖u (k+2)‖-‖u (k+1)‖),
    sq_nonneg (‖u (k+1)‖-‖u k‖)]

theorem driveTotal {z : ℂ} {u f : ℕ → ℂ} (hz : unit z) (h : driven z u f) (N : ℕ) :
    (∑ k ∈ Finset.range N, ‖f k‖^2) ≤ 16 * ∑ k ∈ Finset.range (N+1), ‖u (k+1)‖^2 := by
  have a := Finset.sum_le_sum (s := Finset.range N) fun k _ => driveSquare hz h k
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at a
  have x := Finset.sum_range_succ' (fun k => ‖u (k+1)‖^2) N
  have y := Finset.sum_range_succ' (fun k => ‖u k‖^2) N
  have b := Finset.sum_range_succ (fun k => ‖u k‖^2) N
  have c := Finset.sum_range_succ (fun k => ‖u (k+1)‖^2) N
  rw [h.1,norm_zero] at y
  linarith only [a,x,y,b,c,sq_nonneg ‖u 1‖,sq_nonneg ‖u N‖,sq_nonneg ‖u (N+1)‖]

end LightDeflection.Receiver
