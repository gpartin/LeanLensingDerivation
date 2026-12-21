import LightDeflection.CyclePairing
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def residualRow (n z N k : ℕ) :=
  ∑ j ∈ Finset.range (extent N z), residualWork n k (z+j)

def cycleCost (n z N : ℕ) := pairCap (residualRow n z N) N

theorem costLimit (n z N : ℕ) :
    cycleCost n z N ≤ integralOn workBudget n z N := by
  rw [rowForm]
  apply (pairCapBound (residualRow n z N) N).2.trans
  apply Finset.sum_le_sum
  intro k _
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun _ _ => residualBound ..)

theorem cycleWindow (n z N : ℕ) (hn : 0 < n) (hz : 2 < z) :
    |outerWork n z N - phaseReturn n z N| ≤ cycleCost n z N := by
  rw [phaseFormula n z N hn hz,add_sub_cancel_left,rowForm]
  exact (pairCapBound (residualRow n z N) N).1

theorem phaseCorrection (n z N : ℕ) (hn : 0 < n) (hz : 2 < z) :
    integralOn stiffnessChange n z N =
      phaseReturn n z N - returned n z N + integralOn residualWork n z N := by
  linarith only [phaseFormula n z N hn hz,workFormula n z N hn hz]

def upperWork (n z N : ℕ) := min (supplyLimit n z N) (phaseReturn n z N + cycleCost n z N)
def lowerWork (n z N : ℕ) := max (-absorptionLimit n z N) (phaseReturn n z N - cycleCost n z N)

theorem improvedWork (n z N : ℕ) (hn : 0 < n) (hz : 2 < z) :
    lowerWork n z N ≤ outerWork n z N ∧ outerWork n z N ≤ upperWork n z N := by
  obtain ⟨a,b⟩ := workLimits n z N hn hz
  obtain ⟨c,d⟩ := abs_le.mp (cycleWindow n z N hn hz)
  exact ⟨max_le a (by linarith only [c]),le_min b (by linarith only [d])⟩

theorem improvedParts (n z N : ℕ) (hn : 0 < n) (hz : 2 < z) :
    suppliedPart n z N ≤ (grossCap n z N + upperWork n z N)/2 ∧
    absorbedPart n z N ≤ (grossCap n z N - lowerWork n z N)/2 := by
  obtain ⟨a,b⟩ := improvedWork n z N hn hz
  obtain ⟨c,d⟩ := parts n z N
  constructor <;> linarith only [a,b,c,d,preciseGross n z N]

end LightDeflection.Receiver
