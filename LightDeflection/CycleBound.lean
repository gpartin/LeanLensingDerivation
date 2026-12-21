import LightDeflection.CycleLoad
import LightDeflection.CycleResidual
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def slipBudget (d : ℝ) (x s g a e : ℂ) :=
  d*‖x‖ + (2/361:ℝ)*(‖s‖*‖g‖ + ‖a‖*‖e‖)

theorem productBound (d b : ℝ) (x s g a e r : ℂ) (hr : unit r) (h : |d| ≤ b) :
    let f := (d:ℂ)*x
    let t := ((2/361:ℝ):ℂ)*(star s*g + star a*star r*e)
    ‖f+t‖ ≤ slipBudget b x s g a e ∧ ‖f-t‖ ≤ slipBudget b x s g a e := by
  intro f t
  have v : ‖f‖ + ‖t‖ ≤ slipBudget b x s g a e := by
    unfold f t slipBudget
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0:ℝ)<2/361)]
    refine add_le_add (mul_le_mul_of_nonneg_right h (norm_nonneg _))
      (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,norm_mul,norm_star,norm_star,norm_star,phaseNorm hr,mul_one]
  exact ⟨(norm_add_le ..).trans v,(norm_sub_le ..).trans v⟩

def cBudget (n k z : ℕ) :=
  slipBudget (densityShift psiSize n k z + radialRate n k z * densityShift chiSize n k z)
    (transC n (k+1) z) (slipP n k z) (depthLap (mixArea n (k+1) (k+1)) z)
    (axisP n k z) (depthLap (slipArea n k) z)
def pBudget (n k z : ℕ) :=
  slipBudget (densityShift chiSize n k z + densityShift psiSize n k z)
    (transP n (k+1) z) (slipC n k z) (depthLap (mixArea n (k+1) (k+1)) z)
    (axisC n k z) (depthLap (slipArea n k) z)

theorem bothForces (n k z : ℕ) :
    ‖defectC n k z‖ ≤ cBudget n k z ∧ ‖defectP n k z‖ ≤ pBudget n k z := by
  rw [factorC,factorP]
  exact ⟨(productBound _ _ _ _ _ _ _ _ reference_rotors.2.1 (localLoads n k z).1).1,
    (productBound _ _ _ _ _ _ _ _ reference_rotors.1 (localLoads n k z).2).2⟩

def workBudget (n k z : ℕ) :=
  (cBudget n k z * ‖transC n k z‖ + pBudget n k z * ‖transP n k z‖)/2

theorem residualBound (n k z : ℕ) :
    |residualWork n k z| ≤ workBudget n k z := by
  rw [residualWork,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply ((abs_add_le ..).trans (add_le_add (realPairBound ..) (realPairBound ..))).trans
  rw [norm_mul turnP,phaseNorm turnUnit,one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (bothForces n k z).1 (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (bothForces n k z).2 (norm_nonneg _))

end LightDeflection.Receiver
