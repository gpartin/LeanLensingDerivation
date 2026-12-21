import LightDeflection.MatchFront
import LightDeflection.MatchMix
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

theorem matchedLaunch (n t : ℕ) (h : t+1 ≤ 2*n) :
    referenceSum n (2*(t+1)) (t+1) ≠ 0 ∧
    ‖referenceSum n (2*(t+1)) (t+1)‖ =
      2/361*radius0*‖leadC (testShot 76 n) t‖ := by
  rw [initialMatch _ _ h (by omega)]
  refine ⟨seedActive n t h,?_⟩
  rw [seedOnly _ _ (by omega) (by omega),Nat.add_sub_cancel,springSeed n t h,
    norm_mul,gainNorm,norm_mul,norm_star,norm_mul,norm_pow,phaseNorm reference_rotors.1,
    one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos reference_data.1,mul_assoc]

theorem lateMatch (n m N : ℕ) (l : m ≤ N) :
    referenceSum n (2*m) N - referenceSum n (2*m) m =
    ∑ k ∈ Finset.Ico m N, (springAt n (2*m) k + axisCorrection n (2*m) k) := by
  rw [sumMatch,sumMatch,impulse,impulse,Finset.sum_add_distrib,
    Finset.sum_Ico_eq_sub _ l,Finset.sum_Ico_eq_sub _ l]
  ring

theorem passedFront (n m : ℕ) (hm : 0 < m) (h : m ≤ 2*n) :
    impulse n (2*m) m ≠ 0 ∧
    turning n (2*m) m (m+1) = referenceSum n (2*m) m := by
  have hn : 0 < n := by omega
  constructor
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    exact seedActive n t h
  · rw [initialMatch _ _ h hm,turnStation _ _ _ hn hm,liveTurn]
    have a := notYet n m m hn hm le_rfl (2*m) le_rfl
    have b : turning n (2*m) (m+1) m = 0 := by
      rw [turning,show ((2*m:ℕ):ℤ) = 2*(m:ℤ) by omega]
      simp [along,a.1,a.2]
    rw [b,sub_zero]

end LightDeflection.Receiver
