import LightDeflection.DepthSilence
import LightDeflection.TipDominance
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

theorem tipValue (n m : ℕ) (h : m ≤ 2*n) :
    valueAt n (m+1) (2*m) = leadC (testShot 76 n) m :=
  (congrFun (stationExact 76 n m m h (by omega)).2 0).symm

theorem beforeTip (n t : ℕ) (hn : 0 < n) :
    let z : ℤ := 2*((t+1:ℕ):ℤ)
    valueAt n (t+1) z = 0 ∧ valueAt n (t+1) (z-1) = 0 ∧
      valueAt n (t+1) (z-2) = valueAt n (t+1) (2*t) := by
  intro z
  exact ⟨lineQuiet n t hn z (by unfold z; omega),
    lineQuiet n t hn (z-1) (by unfold z; omega), by rw [show z-2=2*t by unfold z; omega]⟩

theorem positiveEdge (n t : ℕ) (hn : 0 < n) (h : t+1 ≤ 2*n) :
    let m := t+1
    0 < contactTerm n m (2*m) ∧
      (∑ k ∈ Finset.range m, aligned n k (2*m)) = contactTerm n m (2*m) ∧
      (∑ k ∈ Finset.range m, direct n k (2*m)) = 0 := by
  intro m
  obtain ⟨a,b,c⟩ := beforeTip n t hn
  have e : contactTerm n m (2*m) = dotR (leadC (testShot 76 n) m) (leadC (testShot 76 n) t) := by
    unfold m
    rw [contactTerm,contrast,a,b,c,tipValue n (t+1) h,tipValue n t (by omega)]
    simp [dotR]
  have d := directQuiet n m hn
  have w := directTrace n m (2*m)
  rw [edgeDebit,startQuiet n _ (by unfold m; omega),sub_zero,d] at w
  exact ⟨by rw [e]; exact firstTurn (testShot 76 n) t,sub_eq_zero.mp w.symm,d⟩

end LightDeflection.Receiver
