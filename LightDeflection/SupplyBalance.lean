import LightDeflection.SupplySum
import LightDeflection.SupplyRow
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def returned (n z N : ℕ) :=
  (∑ k ∈ Finset.range N, bondPass n k z) - savedRow n z N N

theorem workFormula (n z N : ℕ) (hn : 0 < n) (hz : 2 < z) :
    outerWork n z N = returned n z N + integralOn stiffnessChange n z N := by
  have e := Finset.sum_congr (show Finset.range N = Finset.range N from rfl)
    (fun k hk => reducedRow n k z N hn (Finset.mem_range.mp hk))
  have a : savedRow n z N 0 = 0 :=
    Finset.sum_eq_zero fun j _ => initialSave n (z+j) hn (by omega)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_range_sub,a,sub_zero] at e
  rw [outerWork,e,returned,rowForm]
  ring

theorem netEnvelope (n z N : ℕ) (hn : 0 < n) (hz : 2 < z) :
    |outerWork n z N - returned n z N| ≤ pairedCap variationSize transverseSize n z N := by
  rw [workFormula n z N hn hz,add_sub_cancel_left]
  exact driftBound ..

theorem capParts (n z N : ℕ) (hn : 0 < n) (hz : 2 < z) :
    let g := pairedCap strength movement n z N
    let d := pairedCap variationSize transverseSize n z N
    let b := returned n z N
    suppliedPart n z N ≤ (g + b + d)/2 ∧ absorbedPart n z N ≤ (g - b + d)/2 := by
  intro g d b
  have a := grossBound n z N
  have w := parts n z N
  have e := abs_le.mp (netEnvelope n z N hn hz)
  unfold g d b
  constructor <;> linarith only [a,w.1,w.2,e.1,e.2]

end LightDeflection.Receiver
