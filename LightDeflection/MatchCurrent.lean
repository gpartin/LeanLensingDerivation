import LightDeflection.MatchTorque
import LightDeflection.MatchSource
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def turning (n z t l : ℕ) := along (axisC n t z) (axisP n t z) (transC n l z) (transP n l z)
def liveTurn (n z k : ℕ) := turning n z k (k+1) - turning n z (k+1) k

theorem turnLaw (n z k : ℕ) :
    liveTurn n z (k+1) - liveTurn n z k = springAt n z k := by
  have e := liveProjection n z k
  obtain ⟨a,b⟩ := transverseRecurrence n z
  have c : transverseForce n z true = restoringInput alpha (fun t => transC n t z) := a
  have d : transverseForce n z false = restoringInput beta (fun t => transP n t z) := b
  rw [← e,c,d,(axisDrives n z).1,(axisDrives n z).2]
  simp only [liveTurn,turning,along,restoringInput,star_sub,star_add,star_mul,star_star]
  ring

def impulse (n z N : ℕ) := ∑ k ∈ Finset.range N, springAt n z k

theorem turnSum (n z N : ℕ) :
    impulse n z N = liveTurn n z N - liveTurn n z 0 := by
  simp_rw [impulse,← turnLaw,Finset.sum_range_sub]

theorem turnStation (n m N : ℕ) (hn : 0 < n) (hm : 0 < m) :
    impulse n (2*m) N = liveTurn n (2*m) N := by
  have h (k : ℕ) (le : k ≤ 1) := notYet n m k hn hm (by omega) (2*(m:ℤ)) le_rfl
  have e : liveTurn n (2*m) 0 = 0 := by
    rw [liveTurn,turning,turning,show ((2*m:ℕ):ℤ) = 2*(m:ℤ) by omega]
    simp [along,(h 0 (by decide)).1,(h 0 (by decide)).2,(h 1 le_rfl).1,(h 1 le_rfl).2]
  rw [turnSum,e,sub_zero]

end LightDeflection.Receiver
