import LightDeflection.ForcePair
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

theorem massBounds (p : Shot) (m N : ℕ) (hm : 0 < m) (le : m ≤ N) :
    latePower p m N ≤ 13 * (trailMass p m N + errors p m N) ∧
    trailMass p m N ≤ 48 * latePower p m N + 24 * powerAt p m 0 m + 3 * errors p m N := by
  have a := Finset.sum_le_sum (s := Finset.Ico m N) (fun k _ => (pairBounds p m (k+1) hm).1)
  have b := Finset.sum_le_sum (s := Finset.Ico m N) (fun k _ => (pairBounds p m k hm).2)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Nat.card_Ico,nsmul_eq_mul] at a
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_add_distrib,Finset.sum_const,Nat.card_Ico,nsmul_eq_mul] at b
  refine ⟨a,?_⟩
  have e := shiftedPower p m N le
  unfold latePower at e
  unfold trailMass latePower errors
  linarith only [e,b,powerPositive p m N 0]

theorem lateEq (D n m : ℕ) (hm : m ≤ 2*n) (le : m ≤ D*n) :
    afterAt D n m = pitchStep n * latePower (testShot D n) m (D*n) := by
  have e := splitWeight D n m hm le
  let p := testShot D n
  have z : (∑ k ∈ Finset.range m, powerAt p m 0 k) = 0 :=
    Finset.sum_eq_zero fun k h => silentPower _ _ _ _ (Finset.mem_range.mp h)
  have a := shiftedPower p m (D*n) le
  rw [Finset.sum_Ico_eq_sub _ le,z,sub_zero,← Finset.sum_range_succ] at a
  change latePower p m (D*n) = weight p m (D*n) 0 - powerAt p m 0 m at a
  change _ = pitchStep n * latePower p m (D*n)
  rw [a,mul_sub]
  unfold collectedAt at e
  dsimp only [p]
  linarith only [e]

end LightDeflection.Receiver
