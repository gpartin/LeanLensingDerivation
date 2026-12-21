import LightDeflection.MatchMix
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def backReaction (n z k : ℕ) :=
  (∑ t ∈ Finset.range k, axisCorrection n z t) -
    (pop0:ℂ) * track beta (transverseForce n z false) k

def springRead (n z k : ℕ) := alpha^k * impulse n z k
def returnRead (n z k : ℕ) := alpha^k * backReaction n z k

theorem projectedPulse (n z k : ℕ) :
    springRead n z k + returnRead n z k =
    alpha^k * ((radius0:ℂ) * track alpha (transverseForce n z true) k) := by
  have h := sumMatch n z k
  unfold referenceSum at h
  unfold springRead returnRead backReaction
  linear_combination -alpha^k * h

theorem readRecurrence (n m k : ℕ) (hn : 0 < n) (hm : 0 < m) :
    (radius0:ℂ) * transC n (k+1) (2*m) =
    star alpha * ((radius0:ℂ) * transC n k (2*m)) +
    springRead n (2*m) k + returnRead n (2*m) k := by
  have a : driven alpha (fun t => transC n t (2*m)) (transverseForce n (2*m) true) := by
    refine ⟨(notYet n m 0 hn hm (by omega) _ le_rfl).1,
      (notYet n m 1 hn hm hm _ le_rfl).1,?_⟩
    have c : transverseForce n (2*m) true = restoringInput alpha (fun t => transC n t ↑(2*m:ℕ)) :=
      (transverseRecurrence n (2*m)).1
    rw [c,show ((2*m:ℕ):ℤ) = 2*(m:ℤ) by omega]
    intro j
    simp only [restoringInput]
    ring
  have u : alpha^k * star alpha^k = 1 := by
    rw [mul_comm,← mul_pow,show star alpha*alpha = 1 from reference_rotors.1,one_pow]
  rw [add_assoc,projectedPulse,tracking reference_rotors.1 a]
  linear_combination -(radius0:ℂ)*(transC n (k+1) (2*m)-star alpha*transC n k (2*m))*u

def carryRead (f : ℕ → ℂ) (k : ℕ) :=
  star alpha ^ k * ∑ t ∈ Finset.range (k+1), alpha^t * f t

theorem carryStep (f : ℕ → ℂ) (k : ℕ) :
    carryRead f (k+1) = star alpha * carryRead f k + f (k+1) := by
  rw [carryRead,Finset.sum_range_succ, mul_add,← mul_assoc (star alpha ^ (k+1)) (alpha ^ (k+1)),
    ← mul_pow,show star alpha*alpha = 1 from reference_rotors.1,one_pow,one_mul,
    pow_succ',mul_assoc,carryRead]

end LightDeflection.Receiver
