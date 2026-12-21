import LightDeflection.CyclePhase
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def stepSlip (w : ℂ) (x : ℕ → ℂ) (k : ℕ) := x (k+1) - w*x k
def restoringInput (w : ℂ) (x : ℕ → ℂ) (k : ℕ) :=
  x (k+2) - (w+star w)*x (k+1) + x k

theorem slipTrack (w : ℂ) (hw : unit w) (x : ℕ → ℂ) (k : ℕ) :
    w^k * stepSlip w x k =
    stepSlip w x 0 + track (star w) (restoringInput w x) k := by
  induction k with
  | zero => simp [track]
  | succ k ih =>
    have e : stepSlip w x (k+1) =
        star w*stepSlip w x k + restoringInput w x k := by
      unfold stepSlip restoringInput
      unfold unit at hw
      linear_combination x k * hw
    rw [e,show track (star w) (restoringInput w x) (k+1) =
      track (star w) (restoringInput w x) k +
      star (star w)^(k+1)*restoringInput w x k from Finset.sum_range_succ _ _,
      star_star,← add_assoc,← ih,pow_succ]
    unfold unit at hw
    linear_combination w^k * stepSlip w x k * hw

theorem slipAbel (w : ℂ) (hw : unit w) (x : ℕ → ℂ) (v : ℂ) {m N : ℕ} (h : m ≤ N) :
    ‖star w-v‖ * ‖w^N * stepSlip w x N - w^m * stepSlip w x m‖ ≤
      variation v (restoringInput w x) m N := by
  have u : unit (star w) := by unfold unit; rw [star_star,mul_comm]; exact hw
  rw [slipTrack w hw,slipTrack w hw,add_sub_add_left_eq_sub]
  exact gapBound u v _ h

theorem matchedDrive (w : ℂ) (hw : unit w) (a : ℂ) (N : ℕ) :
    track (star w) (fun k => (star w)^(k+1)*a) N = (N:ℂ)*a := by
  have s (k : ℕ) : star (star w)^(k+1)*((star w)^(k+1)*a) = a := by
    rw [star_star,← mul_assoc,← mul_pow,mul_comm w,show star w*w=1 from hw,one_pow,one_mul]
  simp only [track,s,Finset.sum_const,Finset.card_range,nsmul_eq_mul]

end LightDeflection.Receiver
