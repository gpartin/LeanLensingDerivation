import LightDeflection.SupplyLaw
import LightDeflection.SupplyExit
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

theorem initialSave (n z : ℕ) (hn : 0 < n) (hz : 2 < z) :
    savedWork n 0 z = 0 := by
  have p : transP n 0 z = 0 := by
    change (slabInput n 0).psi z 0 = 0
    simpa only [slabInput,ite_eq_right (not_le.mpr (by omega : 0 < (z:ℤ)))] using
      (gravityAxial 0 0 0).2.2.1
  have a := mixQuiet n 0 hn
  rw [savedWork,pairForm]
  simp [depthLap,a z (by omega),a (z-1) (by omega),a (z+1) (by omega),
    a (z-2) (by omega),a (z+2) (by omega),p,transC,(quietStart n z (by omega)).1,dotR]

theorem siteSplit (n k z : ℕ) :
    siteWork n k z = stiffnessChange n k z +
       (bondPass n k z - bondPass n k (z+1)) - (savedWork n (k+1) z - savedWork n k z) := by
  rw [actualWork,← swapPair,stiffnessChange,savedWork,savedWork]
  ring

def savedRow (n z N k : ℕ) := ∑ j ∈ Finset.range (extent N z), savedWork n k (z+j)

theorem reducedRow (n k z N : ℕ) (hn : 0 < n) (hk : k < N) :
    rowTotal jointWork n z (extent N z) k =
      (∑ j ∈ Finset.range (extent N z), stiffnessChange n k (z+j)) +
      bondPass n k z - (savedRow n z N (k+1) - savedRow n z N k) := by
  let f (j : ℕ) := bondPass n k ((z+j:ℕ):ℤ)
  have a (j : ℕ) :
      siteWork n k (z+j) =
      stiffnessChange n k (z+j) - (f (j+1)-f j) - (savedWork n (k+1) (z+j)-savedWork n k (z+j)) := by
    rw [siteSplit]
    simp only [f,Nat.cast_add,Nat.cast_one,add_assoc]
    ring
  have b : f (extent N z) = 0 := quietPass n k hn _ (by unfold extent; omega)
  have c : f 0 = bondPass n k z := rfl
  change (∑ j ∈ Finset.range (extent N z), siteWork n k (z+j)) = _
  simp_rw [a]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_range_sub,b,c,
    Finset.sum_sub_distrib,savedRow,savedRow]
  ring

end LightDeflection.Receiver
