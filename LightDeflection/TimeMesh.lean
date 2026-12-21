import LightDeflection.DelayError
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

theorem resample (f : ℕ → ℝ) (N r : ℕ) (hr : 0 < r) :
    (∑ k ∈ Finset.range (N*r), f (k/r)) = r * ∑ j ∈ Finset.range N, f j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,ih,Finset.sum_range_succ,mul_add]
    have e (k : ℕ) (hk : k ∈ Finset.range r) : f ((N*r+k)/r) = f N := by
      rw [Nat.add_comm,Nat.add_mul_div_right _ _ hr,Nat.div_eq_of_lt (Finset.mem_range.mp hk),zero_add]
    rw [Finset.sum_congr (show Finset.range r = Finset.range r from rfl) e,
      Finset.sum_const,Finset.card_range,nsmul_eq_mul]

def lateShift (n : ℕ) := lag 76 n (2*n) - lag 76 n n

theorem commonScale (n r : ℕ) (hn : 0 < n) (hr : 0 < r) :
    lateShift n = pitchStep (n*r) *
      ∑ k ∈ Finset.range (76*n*r), tickDiff n (k/r) := by
  rw [lateShift,tickDifference n hn,resample (tickDiff n) (76*n) r hr]
  unfold pitchStep PulseSpeed.mesh
  push_cast
  field_simp

def meshCost (n r : ℕ) :=
  pitchStep (n*r) * ∑ k ∈ Finset.range (76*n*r), |tickDiff n (k/r) - tickDiff r (k/n)|

theorem meshBound (n r : ℕ) (hn : 0 < n) (hr : 0 < r) :
    |lateShift n - lateShift r| ≤ meshCost n r := by
  rw [commonScale n r hn hr,commonScale r n hr hn,show 76*r*n=76*n*r by ring,
    Nat.mul_comm r n,← mul_sub,← Finset.sum_sub_distrib,abs_mul]
  have h : 0 ≤ pitchStep (n*r) := by unfold pitchStep PulseSpeed.mesh; positivity
  rw [abs_of_nonneg h]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) h

end LightDeflection.Receiver
