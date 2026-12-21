import LightDeflection.DepthSilence
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

theorem skipStart (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    (∑ k ∈ Finset.range m, skipFlow n k (2*m)) =
      Complex.normSq (valueAt n (m+1) (2*m-1))/4 := by
  have f (k : ℕ) (hk : k ∈ Finset.range m) :
      skipFlow n k (2*m) = edgeAt n (k+1) (2*m+1) (2*m-1) - edgeAt n k (2*m+1) (2*m-1) := by
    have l := Finset.mem_range.mp hk
    rw [skipFlow,pairFlow,cutIdentity]
    simp [dotR,edgeAt,lineQuiet n k hn (2*m+1) (by omega)]
  rw [Finset.sum_congr rfl f,Finset.sum_range_sub (fun k => edgeAt n k (2*m+1) (2*m-1))]
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let z : ℤ := 2*((t+1:ℕ):ℤ)
  have u := quietStart n (z+1) (by unfold z; omega)
  have w := quietStart n (z-1) (by unfold z; omega)
  have a := lineQuiet n t hn (z+1) (by unfold z; omega)
  have b := lineQuiet n t hn (z-1) (by unfold z; omega)
  have c := lineQuiet n (t+1) hn (z+1) (by unfold z; omega)
  change edgeAt n (t+1) (z+1) (z-1) - edgeAt n 0 (z+1) (z-1) = _
  simp only [edgeAt,a,b,c,u.1,u.2,w.1,w.2]
  simp [edgeTerm,dotR,z]

theorem startBoundary (n m : ℕ) (hm : 2 ≤ m) : boundary n 0 (2*m) = 0 := by
  have u := quietStart n (2*m) (by omega)
  have v := quietStart n (2*m-1) (by omega)
  have w := quietStart n (2*m-2) (by omega)
  simp only [boundary,edgeAt,u.1,u.2,v.1,v.2,w.1,w.2]
  simp [edgeTerm,dotR]

end LightDeflection.Receiver
