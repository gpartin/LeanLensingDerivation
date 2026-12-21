import LightDeflection.SupplyGreen
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

theorem transQuiet (n k : ℕ) (hn : 0 < n) (z : ℤ) (h : 2*(k:ℤ) < z) :
    transP n (k+1) z = 0 := by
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
  have a := (exactInside D n k i g).2.1
  have b : (p.run (k+1)).psi i 0 = 0 :=
    (packetCone p.a p.e p.F (depth p.j) environment.self_of_nhds.1 k i
      (by rw [e,show depth p.j = 0 by rfl]; omega)).2.2.1
  rw [← e]
  exact (congrFun a 0).symm.trans b


theorem mixQuiet (n k : ℕ) (hn : 0 < n) (z : ℤ) (h : 2*(k:ℤ) < z) :
    mixArea n k k z = 0 := by
  cases k with
  | zero =>
    have p : transP n 0 z = 0 := by
      change (slabInput n 0).psi z 0 = 0
      simpa only [slabInput,ite_eq_right (not_le.mpr (by omega : 0 < z))] using
        (gravityAxial 0 0 0).2.2.1
    simp [mixArea,transC,(quietStart n z (by omega)).1,p]
  | succ t =>
    simp [mixArea,transC,lineQuiet n t hn z (by omega),transQuiet n t hn z (by omega)]

theorem quietPass (n k : ℕ) (hn : 0 < n) (z : ℤ) (h : 2*(k:ℤ)+2 < z) :
    bondPass n k z = 0 := by
  have a := mixQuiet n k hn
  simp [bondPass,skewCut,edgeSkew,a z (by omega),a (z-1) (by omega),
    a (z-2) (by omega),a (z+1) (by omega),dotR]

end LightDeflection.Receiver
