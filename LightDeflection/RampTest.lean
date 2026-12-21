import LightDeflection.ForceRamp
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

theorem oneProjection (D n m : ℕ) (hn : 0 < n) (le : m ≤ D*n) (t : ℝ) :
    2*t*(pitchStep n * ramp (testShot D n) m (D*n)) - (D:ℝ)*t^2 ≤ driveWeight D n m := by
  have s : 0 ≤ pitchStep n := by unfold pitchStep PulseSpeed.mesh; positivity
  have g := mul_le_mul_of_nonneg_left (rampFloor (testShot D n) le t) s
  have b : ((D*n-m:ℕ):ℝ) ≤ ((D*n:ℕ):ℝ) := by exact_mod_cast Nat.sub_le _ _
  have k := mul_le_mul_of_nonneg_left b s
  rw [Nat.cast_mul,mul_left_comm,(scaledInterval D n hn).1,mul_one] at k
  unfold driveWeight
  linarith only [g,mul_le_mul_of_nonneg_right k (sq_nonneg t)]

theorem rampTest (m : ℕ → ℕ) (r : ∀ n, n ≤ m n ∧ m n ≤ 2*n) {ε : ℝ} (he : 0 < ε)
    (h : ∀ᶠ n in atTop, ε ≤ |pitchStep n * ramp (testShot 76 n) (m n) (76*n)|) :
    sustained (fun n => afterAt 76 n (m n)) := by
  apply (forceIff 76 (by decide) m r).mpr
  refine ⟨ε^2/76,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n hn p
  have b := oneProjection 76 n (m n) p (by have := r n; omega)
  rcases le_abs.mp hn with u|u
  · have a := b (ε/76)
    norm_num at a
    linarith only [a,mul_le_mul_of_nonneg_left u he.le]
  · have a := b (-ε/76)
    norm_num at a
    linarith only [a,mul_le_mul_of_nonneg_left u he.le]

end LightDeflection.Receiver
