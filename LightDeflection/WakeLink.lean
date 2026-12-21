import LightDeflection.WakeWork
import LightDeflection.WakeEdge
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

theorem motionNonneg (q : History) (k : ℕ) (i : CubicSite) : 0 ≤ psiMotion q k i :=
  div_nonneg (Complex.normSq_nonneg _) (by norm_num)

theorem jointNonneg (q : History) (k : ℕ) (i : CubicSite) : 0 ≤ jointEnergy q k i :=
  add_nonneg (Carrier.positive ..) (motionNonneg ..)

theorem linkFloor (n k z : ℕ) :
    2 * Complex.normSq (valueAt n (k+1) (z+1) - valueAt n k z) ≤
      Carrier.energy (planeHistory n) k (axisCell z) := by
  let i := axisCell z
  let f (y : ℤ) := Carrier.linkEnergy (valueAt n k (depth i)) (valueAt n (k+1) (depth i))
    (valueAt n k y) (valueAt n (k+1) y)
  have a (y : ℤ) : 0 ≤ f y :=
    div_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (by norm_num)
  have b : 2 * Complex.normSq (valueAt n (k+1) (depth i+1) - valueAt n k (depth i))
      ≤ 8*f (depth i+1) := by
    unfold f Carrier.linkEnergy
    linarith only [Complex.normSq_nonneg (valueAt n k (depth i+1) - valueAt n (k+1) (depth i))]
  rw [Carrier.energy]
  apply le_add_of_nonneg_of_le (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))
  change _ ≤ ∑ d, c19Weight d * f (depth (nb i d))
  rw [layerSum,← show depth i = (z:ℤ) from axisDepth z]
  linarith only [b,a (depth i),a (depth i-1),a (depth i-2),a (depth i+2)]

theorem behindFront (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    2 * Complex.normSq (valueAt n (k+1) (2*k)) ≤
      Carrier.energy (planeHistory n) k (axisCell (2*k-1)) := by
  have t := linkFloor n k (2*k-1)
  have z : valueAt n k ((2*k-1:ℕ):ℤ) = 0 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact lineQuiet n j hn _ (by omega)
  rw [z,sub_zero,show ((2*k-1:ℕ):ℤ)+1 = 2*k by omega] at t
  exact t

end LightDeflection.Receiver
