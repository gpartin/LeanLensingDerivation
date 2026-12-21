import LightDeflection.BudgetSeed
noncomputable section
namespace LightDeflection.Receiver
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000
open LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LightDeflection.EntranceTiming
open LightDeflection.PulseSpeed

theorem costEven (e d : ℝ) : storedCost e (-d) = storedCost e d := by
  simp only [storedCost,neg_neg,add_comm]

theorem uniformStart (n : ℕ) (z : ℤ) (hz : z ≤ -2) :
    localStore n 0 z = unitCost (pitchStep n) := by
  rw [startStore]
  simp only [seam,ite_eq_left (show z ≤ 0 by omega),ite_eq_left (show z-1 ≤ 0 by omega),
    ite_eq_left (show z+1 ≤ 0 by omega),ite_eq_left (show z-2 ≤ 0 by omega),
    ite_eq_left (show z+2 ≤ 0 by omega)]
  push_cast
  rw [sub_self,sub_sub_cancel,sub_sub_cancel,show ∀ a : ℝ, (z:ℝ)-(z+a) = -a by intro a; ring,
    show (z:ℝ)-(z+2) = -2 by ring,costEven,costEven,unitCost]
  ring

theorem occupiedEdge (n : ℕ) :
    localStore n 0 1 = 9/2 ∧ localStore n 0 2 = 1/2 := by
  norm_num [startStore,seam]

theorem incidentEdge (n : ℕ) :
    localStore n 0 (-1) + localStore n 0 0 = 2*unitCost (pitchStep n) + 5 -
      8*storedCost (pitchStep n) 1 - 2*storedCost (pitchStep n) 2 := by
  norm_num [startStore,seam,unitCost,costEven]
  ring

theorem darkStart (n : ℕ) (z : ℤ) (hz : 3 ≤ z) : localStore n 0 z = 0 := by
  rw [startStore]
  simp only [seam,ite_eq_right (show ¬z ≤ 0 by omega),ite_eq_right (show ¬z-1 ≤ 0 by omega),
    ite_eq_right (show ¬z+1 ≤ 0 by omega),ite_eq_right (show ¬z-2 ≤ 0 by omega),
    ite_eq_right (show ¬z+2 ≤ 0 by omega)]
  ring

end LightDeflection.Receiver
