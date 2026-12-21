import LightDeflection.SupplyBounds
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

theorem notYet (n m k : ℕ) (hn : 0 < n) (hm : 0 < m) (hk : k ≤ m)
    (z : ℤ) (hz : 2*(m:ℤ) ≤ z) :
    transC n k z = 0 ∧ transP n k z = 0 := by
  cases k with
  | zero =>
    refine ⟨(quietStart n z (by omega)).1,?_⟩
    change (slabInput n 0).psi z 0 = 0
    simpa only [slabInput,ite_eq_right (not_le.mpr (by omega : 0 < z))] using
      (gravityAxial 0 0 0).2.2.1
  | succ k => exact ⟨lineQuiet n k hn z (by omega),transQuiet n k hn z (by omega)⟩

theorem delayChange (n m k z : ℕ) (hn : 0 < n) (hm : 0 < m) (hk : k ≤ m)
    (hz : 2*m ≤ z) :
    stiffnessChange n k z = 0 ∧ transverseSize n k z = 0 := by
  obtain ⟨a,b⟩ := notYet n m k hn hm hk z (by omega)
  simp [stiffnessChange,actionPair,transverseSize,pairLength,a,b,dotR]

theorem firstDrift (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    driftCap n (2*m) (m+1) = 0 ∧ driftCap n (2*m) m = 0 := by
  have a (N : ℕ) (le : N ≤ m+1) : driftCap n (2*m) N = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    have t := Finset.mem_range.mp (Finset.mem_product.mp hu).1
    rw [atRecord,atRecord,(delayChange n m u.1 (2*m+u.2) hn hm (by omega) (by omega)).2,
      mul_zero,zero_div]
  exact ⟨a _ le_rfl,a _ (by omega)⟩

theorem firstWork (n m : ℕ) (hn : 0 < n) (hm : 2 ≤ m) :
    outerWork n (2*m) m = -savedRow n (2*m) m m := by
  have a := preciseDrift n (2*m) m hn (by omega)
  rw [(firstDrift n m hn (by omega)).2,abs_nonpos_iff,sub_eq_zero] at a
  have b : (∑ k ∈ Finset.range m, bondPass n k ((2*m:ℕ):ℤ)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have e := Finset.mem_range.mp hk
    have s (z : ℤ) (h : 2*(m:ℤ) ≤ z) : mixArea n k (k+1) z = 0 ∧ mixArea n k k z = 0 := by
      obtain ⟨u,v⟩ := notYet n m (k+1) hn (by omega) e z h
      exact ⟨by simp [mixArea,u,v],mixQuiet n k hn z (by omega)⟩
    obtain ⟨p,q⟩ := s ((2*m:ℕ):ℤ) (by omega)
    obtain ⟨r,t⟩ := s (((2*m:ℕ):ℤ)+1) (by omega)
    simp only [bondPass,skewCut,edgeSkew,p,q,r,t]
    simp [dotR]
  rw [a,returned,b,zero_sub]

end LightDeflection.Receiver
