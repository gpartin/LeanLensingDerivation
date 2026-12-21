import LightDeflection.FloorMean
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def pairSpeed (a b : ℂ) := Real.sqrt (‖a‖^2 + ‖b‖^2)

theorem speedSq (a b : ℂ) : pairSpeed a b ^ 2 = ‖a‖^2 + ‖b‖^2 :=
  Real.sq_sqrt (by positivity)

theorem speedStep (x y a b : ℂ) :
    pairSpeed x y ≤ pairSpeed a b + (‖x-a‖ + ‖y-b‖) := by
  have u : 0 ≤ pairSpeed a b := Real.sqrt_nonneg _
  have g : ‖a‖ ≤ pairSpeed a b := by nlinarith [speedSq a b,sq_nonneg ‖b‖]
  have h : ‖b‖ ≤ pairSpeed a b := by nlinarith [speedSq a b,sq_nonneg ‖a‖]
  have v := pow_le_pow_left₀ (norm_nonneg x) (norm_le_norm_sub_add x a) 2
  have w := pow_le_pow_left₀ (norm_nonneg y) (norm_le_norm_sub_add y b) 2
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  nlinarith only [speedSq a b,v,w,mul_le_mul_of_nonneg_left g (norm_nonneg (x-a)),
    mul_le_mul_of_nonneg_left h (norm_nonneg (y-b)),
    mul_nonneg (norm_nonneg (x-a)) (norm_nonneg (y-b))]

def nextSpeed (n z k : ℕ) := pairSpeed
  (transC n (k+2) z - transC n (k+1) z) (transP n (k+2) z - transP n (k+1) z)

def freeMove (w : ℂ) (x : ℕ → ℂ) (k : ℕ) :=
  (w + star w)*x (k+1) - x k - x (k+1)

def freeSpeed (n z k : ℕ) := pairSpeed
  (freeMove alpha (fun j => transC n j z) k) (freeMove beta (fun j => transP n j z) k)

theorem speedEnergy (n z k : ℕ) :
    361/2 * nextSpeed n z k ^ 2 = motionAt n z (k+1) := by
  rw [nextSpeed,speedSq,motionAt,Dynamic.kinetic,Dynamic.kinetic,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,show k+1+1=k+2 by rfl]
  ring

theorem freeStepError (n m k : ℕ) (hm : 0 < m) (r : m ≤ 2*n)
    (l : m ≤ k) (u : k < 76*n) :
    nextSpeed n (2*m) k ≤ freeSpeed n (2*m) k + kickSize (testShot 76 n) m k := by
  obtain ⟨a,b⟩ := matchedKicks n m k hm r l u
  have c : transverseForce n (2*m) true =
      restoringInput alpha (fun j => transC n j ↑(2*m:ℕ)) := (transverseRecurrence n (2*m)).1
  have d : transverseForce n (2*m) false =
      restoringInput beta (fun j => transP n j ↑(2*m:ℕ)) := (transverseRecurrence n (2*m)).2
  have e (w : ℂ) (x : ℕ → ℂ) :
      restoringInput w x k = x (k+2) - x (k+1) - freeMove w x k := by
    unfold restoringInput freeMove
    ring
  rw [kickSize,← a,← b,c,d,e,e]
  exact speedStep ..

end LightDeflection.Receiver
