import LightDeflection.RecordBounds
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

theorem quietStart (n : ℕ) (z : ℤ) (h : 0 < z) :
    valueAt n 0 z = 0 ∧ valueAt n 1 z = 0 := by
  have a (k : ℕ) (u : k = 0 ∨ k = 1) : valueAt n k z = 0 := by
    have w : lineRun n k = slabInput n k := by rcases u with rfl|rfl <;> rfl
    rw [valueAt,w]
    simpa only [slabInput,ite_eq_right (not_le.mpr h)] using (gravityAxial 0 k 0).1
  exact ⟨a 0 (Or.inl rfl),a 1 (Or.inr rfl)⟩

theorem lineQuiet (n k : ℕ) (hn : 0 < n) (z : ℤ) (h : 2*(k:ℤ) < z) :
    valueAt n (k+1) z = 0 := by
  let i : CubicSite := ![0,0,z]
  let D := k+z.toNat
  have e : depth i = z := by simp [i,depth]
  have g : ∀ r, |i r| + k ≤ ((D:ℤ)+3)*n := by
    have u : D+3 ≤ (D+3)*n := Nat.le_mul_of_pos_right _ hn
    have l : ((D:ℤ)+3) ≤ ((D:ℤ)+3)*n := by exact_mod_cast u
    intro r
    apply le_trans _ l
    have b : |z| = z := abs_of_pos (by omega)
    fin_cases r <;> simp [i,D,b] <;> omega
  let p := testShot D n
  have a := (exactInside D n k i g).2.2
  have b : (p.run (k+1)).chi i 0 = 0 :=
    (packetCone p.a p.e p.F (depth p.j) environment.self_of_nhds.1 k i
      (by rw [e,show depth p.j = 0 by rfl]; omega)).1
  rw [← e]
  exact (congrFun a 0).symm.trans b

theorem directQuiet (n m : ℕ) (hn : 0 < n) :
    (∑ k ∈ Finset.range m, direct n k (2*m)) = 0 := by
  apply Finset.sum_eq_zero
  intro k hk
  have le := Finset.mem_range.mp hk
  simp [direct,lineQuiet n k hn (2*m) (by omega),dotR]

end LightDeflection.Receiver
