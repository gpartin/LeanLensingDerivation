import LightDeflection.MarkedEntrance
import LightDeflection.FrontThreshold
noncomputable section
namespace LightDeflection.Receiver
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic hiding ratio
open LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes hiding A B
open LightDeflection.PulseSpeed
open LightDeflection.MaxwellReuse
open LightDeflection.PulseComparison
set_option maxHeartbeats 1200000
open LightDeflection.EntranceTiming

/-- Two conjugate phase channels of the local populated oscillator. -/
def track (z : ℂ) (f : ℕ → ℂ) (N : ℕ) :=
  ∑ k ∈ Finset.range N, (star z)^(k+1) * f k

def pair (z : ℂ) (f : ℕ → ℂ) (N : ℕ) := ‖track z f N‖ + ‖track (star z) f N‖

def driven (z : ℂ) (x f : ℕ → ℂ) : Prop :=
  x 0 = 0 ∧ x 1 = 0 ∧ ∀ k, x (k+2) = (z+star z)*x (k+1) - x k + f k

theorem tracking {z : ℂ} {x f : ℕ → ℂ} (u : unit z) (h : driven z x f) (N : ℕ) :
    track z f N = star z ^ N * (x (N+1) - star z * x N) := by
  induction N with
  | zero => simp [track,h.1,h.2.1]
  | succ n ih =>
    rw [show track z f (n+1) = track z f n + star z^(n+1)*f n from
      Finset.sum_range_succ _ _,ih,h.2.2,pow_succ]
    unfold unit at u
    linear_combination -(star z)^n * x (n+1) * u

theorem channelNorm {z : ℂ} {x f : ℕ → ℂ} (u : unit z) (h : driven z x f) (N : ℕ) :
    ‖track z f N‖ = ‖x (N+1) - star z * x N‖ ∧
    ‖track (star z) f N‖ = ‖x (N+1) - z * x N‖ := by
  have a : ‖z‖ = 1 := by
    have e := norm_unit u
    rw [Complex.normSq_eq_norm_sq] at e
    nlinarith [norm_nonneg z]
  have w : unit (star z) := by unfold unit; rw [star_star,mul_comm]; exact u
  have g : driven (star z) x f := by unfold driven; rw [star_star,add_comm (star z)]; exact h
  rw [tracking u h,tracking w g,star_star,norm_mul,norm_mul (z^N),norm_pow,norm_pow,norm_star,a]
  simp

theorem comparison {z : ℂ} {x f : ℕ → ℂ} (u : unit z) (hi : 0.36 < z.im)
    (h : driven z x f) (N : ℕ) :
    0.72*‖x N‖ ≤ pair z f N ∧ pair z f N ≤ 2*(‖x N‖ + ‖x (N+1)‖) := by
  obtain ⟨a,b⟩ := channelNorm u h N
  have d : ‖z‖ = 1 := by
    have e := norm_unit u
    rw [Complex.normSq_eq_norm_sq] at e
    nlinarith [norm_nonneg z]
  rw [pair,a,b]
  constructor
  · have t : 0.72 ≤ ‖z-star z‖ := by
      have c := Complex.im_le_norm (z-star z)
      simp at c ⊢
      linarith
    have m := norm_sub_le (x (N+1)-star z*x N) (x (N+1)-z*x N)
    rw [show x (N+1)-star z*x N-(x (N+1)-z*x N) = (z-star z)*x N by ring,norm_mul] at m
    exact (mul_le_mul_of_nonneg_right t (norm_nonneg _)).trans m
  · have e := add_le_add (norm_sub_le (x (N+1)) (star z*x N)) (norm_sub_le (x (N+1)) (z*x N))
    rw [norm_mul,norm_mul,norm_star,d] at e
    linarith

end LightDeflection.Receiver
