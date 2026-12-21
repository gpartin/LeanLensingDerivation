import LightDeflection.SupplyBalance
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def directCap (f g : ℕ → ℕ → ℕ → ℝ) (n z N : ℕ) :=
  ∑ u ∈ records z N, atRecord f n z u * atRecord g n z u / 2

theorem capOrder (f g : ℕ → ℕ → ℕ → ℝ) (n z N : ℕ) :
    directCap f g n z N ≤ pairedCap f g n z N := by
  rw [directCap,← Finset.sum_div]
  exact div_le_div_of_nonneg_right
    (Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)) (by norm_num)

def grossCap := directCap strength movement
def driftCap := directCap variationSize transverseSize

theorem preciseGross (n z N : ℕ) : grossWork n z N ≤ grossCap n z N :=
  Finset.sum_le_sum fun _ _ => siteWorkBound ..

theorem preciseDrift (n z N : ℕ) (hn : 0 < n) (hz : 2 < z) :
    |outerWork n z N - returned n z N| ≤ driftCap n z N := by
  rw [workFormula n z N hn hz,add_sub_cancel_left,integralOn]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => changeBound ..)

def supplyLimit (n z N : ℕ) := min (grossCap n z N) (returned n z N + driftCap n z N)
def absorptionLimit (n z N : ℕ) := min (grossCap n z N) (driftCap n z N - returned n z N)

theorem workLimits (n z N : ℕ) (hn : 0 < n) (hz : 2 < z) :
    -absorptionLimit n z N ≤ outerWork n z N ∧ outerWork n z N ≤ supplyLimit n z N := by
  have a : |outerWork n z N| ≤ grossCap n z N := by
    rw [← sumIsWork,integralOn]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (preciseGross ..)
  have b := abs_le.mp (preciseDrift n z N hn hz)
  rw [supplyLimit,absorptionLimit,neg_le,le_min_iff,le_min_iff]
  constructor <;> constructor <;> linarith only [(abs_le.mp a).1,(abs_le.mp a).2,b.1,b.2]

theorem separateLimits (n z N : ℕ) (hn : 0 < n) (hz : 2 < z) :
    suppliedPart n z N ≤ (grossCap n z N + supplyLimit n z N)/2 ∧
    absorbedPart n z N ≤ (grossCap n z N + absorptionLimit n z N)/2 := by
  obtain ⟨l,u⟩ := workLimits n z N hn hz
  obtain ⟨a,b⟩ := parts n z N
  constructor <;> linarith only [a,b,l,u,preciseGross n z N]

end LightDeflection.Receiver
