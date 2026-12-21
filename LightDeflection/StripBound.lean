import LightDeflection.StripRecord
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

theorem initialQuiet (D n : ℕ) (hn : 2 ≤ n) : held D n 0 = 0 := by
  let q := (testShot D n).run
  have silent (i : CubicSite) (hi : 0 < depth i) :
      Carrier.amp q 0 i = 0 ∧ Carrier.amp q 1 i = 0 := by
    have l : ¬depth i ≤ depth (testShot D n).j := by
      simpa [testShot,depth] using hi
    change ((packet _ _ _ _ _ 0).chi i 0 = 0) ∧ ((packet _ _ _ _ _ 1).chi i 0 = 0)
    simp only [packet,cross,evolve,Dynamic.join,ite_eq_right l]
    exact ⟨(gravityAxial 0 0 i).1,(gravityAxial 0 1 i).1⟩
  apply Finset.sum_eq_zero
  intro r _
  let i := axisCell (2*n+r)
  have e : depth i = ((2*n+r:ℕ):ℤ) := axisDepth _
  obtain ⟨u,v⟩ := silent i (by omega)
  change Carrier.energy q 0 i = 0
  unfold Carrier.energy
  rw [u,v,sub_self,map_zero,mul_zero,zero_add]
  apply Finset.sum_eq_zero
  intro d _
  obtain ⟨a,b⟩ := silent (nb i d) (by rw [stepDepth]; have := (bounds d).1; omega)
  simp [Carrier.linkEnergy,a,b]

def loss (D n k : ℕ) := max 0 (-convertedAt D n k)
def gain (D n k : ℕ) := max 0 (convertedAt D n k)

theorem stripBounds (D n N : ℕ) (hn : 2 ≤ n) (h : N ≤ D*n) :
    let entry := ∑ k ∈ Finset.range N, through n k (2*n)
    let exitFlow := ∑ k ∈ Finset.range N, through n k (4*n)
    entry - (∑ k ∈ Finset.range N, loss D n k) - held D n N ≤ exitFlow ∧
    exitFlow ≤ entry + ∑ k ∈ Finset.range N, gain D n k := by
  dsimp only
  rw [stripRecord D n N h,initialQuiet D n hn,sub_zero]
  have pos : 0 ≤ held D n N := Finset.sum_nonneg fun _ _ => Carrier.positive _ _ _
  have u : (∑ k ∈ Finset.range N, convertedAt D n k) ≤ ∑ k ∈ Finset.range N, gain D n k :=
    Finset.sum_le_sum fun _ _ => le_max_right _ _
  have v : -(∑ k ∈ Finset.range N, convertedAt D n k) ≤ ∑ k ∈ Finset.range N, loss D n k := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun _ _ => le_max_right _ _
  constructor <;> linarith only [u,v,pos]

end LightDeflection.Receiver
