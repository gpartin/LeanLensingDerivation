import LightDeflection.PaySigns
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

/-- Six units of the weighted stencil stay on the same depth plane. -/
theorem sameDepthEnergy (n z k : ℕ) :
    343 * motionAt n z k ≤ 361 * jointEnergy (planeHistory n) k (axisCell z) := by
  let i := axisCell z
  let f (y : ℤ) := Carrier.linkEnergy (valueAt n k (depth i)) (valueAt n (k+1) (depth i))
    (valueAt n k y) (valueAt n (k+1) y)
  have a (y : ℤ) : 0 ≤ f y :=
    div_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (by norm_num)
  have e : 6 * f (depth i) ≤ ∑ d, c19Weight d * f (depth (nb i d)) := by
    rw [layerSum]
    exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (add_nonneg (a _) (a _)))) (a _)) (a _)
  have t : f (depth i) =
      Complex.normSq (valueAt n (k+1) (depth i) - valueAt n k (depth i))/2 := by
    unfold f Carrier.linkEnergy
    simp only [Complex.normSq_eq_norm_sq,norm_sub_rev (valueAt n k (depth i))]
    ring
  rw [t] at e
  have p := motionNonneg (planeHistory n) k i
  have h : motionAt n z k = Dynamic.kinetic (valueAt n k (depth i)) (valueAt n (k+1) (depth i))
      + psiMotion (planeHistory n) k i := by
    simp only [motionAt,transC,transP,psiMotion,i,planeHistory,spread,Function.comp_apply,axisDepth,valueAt]
  rw [h,jointEnergy,Carrier.energy]
  change 343 * (_ + psiMotion (planeHistory n) k i) ≤
    361 * (337/2*Complex.normSq (valueAt n (k+1) (depth i) - valueAt n k (depth i)) +
      (∑ d, c19Weight d * f (depth (nb i d))) + psiMotion (planeHistory n) k i)
  unfold Dynamic.kinetic
  linear_combination 361*e + 18*p

theorem exteriorRatio (n z N : ℕ) :
    343 * exteriorMotion n z N ≤ 361 * outerHold n z N := by
  rw [exteriorMotion,outerHold,rowTotal,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => sameDepthEnergy n (z+j) N

theorem springLower (n z N : ℕ) (hn : 0 < n) (hz : 2 < z) :
    343 * exteriorPay n z N + 18 * exteriorTaken n z N ≤ 361 * netCut n N z := by
  rw [workAcross _ _ _ hn hz,linkChange]
  have b := regionBalance n z N hn (by omega)
  linarith only [b,exteriorRatio n z N]

end LightDeflection.Receiver
