import LightDeflection.MatchCurrent
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def referenceSum (n z N : ℕ) :=
  (radius0:ℂ) * track alpha (transverseForce n z true) N +
  (pop0:ℂ) * track beta (transverseForce n z false) N

def axisCorrection (n z k : ℕ) :=
  along (axialInput n z true k) (axialInput n z false k)
      (transC n (k+1) z) (transP n (k+1) z) -
  along (axisC n (k+1) z - alpha^(k+1)*(radius0:ℂ))
      (axisP n (k+1) z - beta^(k+1)*(pop0:ℂ))
      (transverseForce n z true k) (transverseForce n z false k)

theorem forceMatch (n z k : ℕ) :
    (radius0:ℂ) * (star alpha ^ (k+1) * transverseForce n z true k) +
    (pop0:ℂ) * (star beta ^ (k+1) * transverseForce n z false k) =
    springAt n z k + axisCorrection n z k := by
  rw [← liveProjection]
  simp only [along,axisCorrection,star_sub,star_mul,star_pow,Complex.star_def,Complex.conj_ofReal]
  ring

theorem sumMatch (n z N : ℕ) :
    referenceSum n z N = impulse n z N + ∑ k ∈ Finset.range N, axisCorrection n z k := by
  simp only [referenceSum,track,Finset.mul_sum,← Finset.sum_add_distrib,impulse,forceMatch]

theorem initialMatch (n m : ℕ) (r : m ≤ 2*n) (hm : 0 < m) :
    referenceSum n (2*m) m = impulse n (2*m) m := by
  rw [sumMatch]
  have hn : 0 < n := by omega
  have a : (∑ k ∈ Finset.range m, axisCorrection n (2*m) k) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have l := Finset.mem_range.mp hk
    obtain ⟨u,v⟩ := beforeRotation n m k r l
    obtain ⟨c,d⟩ := notYet n m (k+1) hn hm l (2*m) le_rfl
    simp only [axisCorrection,show ((2*m:ℕ):ℤ) = 2*(m:ℤ) by omega,u,v,c,d,along,
      sub_self,star_zero,mul_zero,zero_mul,add_zero]
  rw [a,add_zero]

end LightDeflection.Receiver
