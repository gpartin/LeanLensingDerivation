import LightDeflection.MatchLayer
import LightDeflection.MatchCurrent
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

theorem springSeed (n t : ℕ) (r : t+1 ≤ 2*n) :
    springAt n (2*(t+1)) t =
      Dynamic.gain * (star (alpha^(t+1)*(radius0:ℂ)) * leadC (testShot 76 n) t) := by
  have hn : 0 < n := by omega
  let z : ℤ := 2*((t+1:ℕ):ℤ)
  have u := (beforeRotation n (t+1) t r (by omega)).1
  obtain ⟨a,b,c⟩ := beforeTip n t hn
  have d := lineQuiet n t hn (z+1) (by unfold z; omega)
  have e := lineQuiet n t hn (z+2) (by unfold z; omega)
  rw [springDepth,show ((2*(t+1):ℕ):ℤ) = z by unfold z; omega]
  change axisC n (t+1) z = _ at u
  change valueAt n (t+1) z = 0 at a
  change valueAt n (t+1) (z-1) = 0 at b
  change valueAt n (t+1) (z-2) = valueAt n (t+1) (2*t) at c
  simp only [transC,depthLap,u,a,b,c,d,e,tipValue n t (by omega)]
  ring

theorem seedOnly (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    impulse n (2*m) m = springAt n (2*m) (m-1) := by
  have u : impulse n (2*m) (m-1) = 0 := by
    rw [turnStation n m _ hn hm,liveTurn,turning,turning,
      show ((2*m:ℕ):ℤ) = 2*(m:ℤ) by omega]
    obtain ⟨a,b⟩ := notYet n m (m-1) hn hm (by omega) (2*m) le_rfl
    obtain ⟨c,d⟩ := notYet n m (m-1+1) hn hm (by omega) (2*m) le_rfl
    simp only [along,a,b,c,d,mul_zero,add_zero,sub_self]
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simp only [Nat.succ_sub_one] at *
  rw [impulse,Finset.sum_range_succ,← impulse,u,zero_add]

theorem seedActive (n t : ℕ) (r : t+1 ≤ 2*n) :
    impulse n (2*(t+1)) (t+1) ≠ 0 := by
  rw [seedOnly _ _ (by omega) (by omega),Nat.add_sub_cancel,springSeed n t r]
  have a : ‖alpha‖ = 1 := phaseNorm reference_rotors.1
  have b : alpha ≠ 0 := norm_pos_iff.mp (by rw [a]; norm_num)
  have c : (radius0:ℂ) ≠ 0 := by exact_mod_cast reference_data.1.ne'
  have d : leadC (testShot 76 n) t ≠ 0 := Complex.normSq_pos.mp (frontNonzero _ _)
  exact mul_ne_zero gainNe (mul_ne_zero (star_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ b) c)) d)

end LightDeflection.Receiver
