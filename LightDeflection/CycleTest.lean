import LightDeflection.CycleWindow
import LightDeflection.CycleLimit
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

theorem noRigidArrival (n m : ℕ) (hm : 0 < m) (h : m ≤ 2*n) :
    axisC n (m+1) (2*m) ≠ alpha*axisC n m (2*m) ∧
    axisP n (m+1) (2*m) = beta*axisP n m (2*m) := by
  have s := receiverSlip n m hm h
  exact ⟨sub_ne_zero.mp (norm_pos_iff.mp (lt_trans (by positivity) s.1)),
    sub_eq_zero.mp s.2.2⟩

theorem rigidStep (n k z : ℕ)
    (d : densityShift chiSize n k z = 0) (e : densityShift psiSize n k z = 0)
    (a : ∀ j : ℤ, slipC n k j = 0) (b : ∀ j : ℤ, slipP n k j = 0) :
    defectC n k z = 0 ∧ defectP n k z = 0 ∧ residualWork n k z = 0 := by
  have t := bothForces n k z
  have s (j) : slipArea n k j = 0 := by simp [slipArea,a,b]
  have h : depthLap (slipArea n k) z = 0 := by simp [depthLap,s]
  simp only [cBudget,pBudget,slipBudget,d,e,a,b,h,norm_zero,zero_mul,mul_zero,
    add_zero] at t
  have u := norm_eq_zero.mp (le_antisymm t.1 (norm_nonneg _))
  have v := norm_eq_zero.mp (le_antisymm t.2 (norm_nonneg _))
  exact ⟨u,v,by simp [residualWork,u,v,dotR]⟩

theorem signCredit (a b : ℝ) :
    cancelledPart a b = min (max 0 a) (max 0 (-b)) + min (max 0 (-a)) (max 0 b) := by
  unfold cancelledPart
  rw [abs_eq_max_neg,abs_eq_max_neg,abs_eq_max_neg]
  grind

theorem exactReverse (a : ℝ) : cancelledPart a (-a) = |a| := by
  simp [cancelledPart]

end LightDeflection.Receiver
