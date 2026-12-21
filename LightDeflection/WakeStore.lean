import LightDeflection.WakeWork
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

theorem initialJoint (n z : ℕ) (hz : 2 < z) :
    jointEnergy (planeHistory n) 0 (axisCell z) = 0 := by
  let i := axisCell z
  have e : depth i = (z:ℤ) := axisDepth z
  have a : 0 < depth i := by omega
  have w : psiMotion (planeHistory n) 0 i = 0 := by
    have b : ∀ k, k = 0 ∨ k = 1 → (planeHistory n k).psi i 0 = 0 := by
      intro k hk
      have t : lineRun n k = slabInput n k := by rcases hk with rfl|rfl <;> rfl
      simpa only [planeHistory,spread,Function.comp_apply,t,slabInput,ite_eq_right (not_le.mpr a)] using (gravityAxial 0 k 0).2.2.1
    simp [psiMotion,Dynamic.kinetic,b 0 (Or.inl rfl),b 1 (Or.inr rfl)]
  change jointEnergy (planeHistory n) 0 i = _
  rw [jointEnergy,w,add_zero]
  have silent (j : CubicSite) (h : 0 < depth j) :
      Carrier.amp (planeHistory n) 0 j = 0 ∧ Carrier.amp (planeHistory n) 1 j = 0 :=
    quietStart n _ h
  obtain ⟨u,v⟩ := silent i a
  unfold Carrier.energy
  rw [u,v,sub_self,map_zero,mul_zero,zero_add]
  apply Finset.sum_eq_zero
  intro d _
  obtain ⟨x,y⟩ := silent (nb i d) (by rw [stepDepth]; have := (bounds d).1; omega)
  simp [Carrier.linkEnergy,x,y]

def rowTotal (f : History → ℕ → CubicSite → ℝ) (n z L k : ℕ) :=
  ∑ j ∈ Finset.range L, f (planeHistory n) k (axisCell (z+j))

theorem rowStep (n z L k : ℕ) :
    rowTotal jointEnergy n z L (k+1) - rowTotal jointEnergy n z L k =
      rowTotal jointWork n z L k + (through n k z - through n k (z+L)) := by
  let f (j : ℕ) := through n k ((z+j:ℕ):ℤ)
  have a (j : ℕ) (_ : j ∈ Finset.range L) :
      jointEnergy (planeHistory n) (k+1) (axisCell (z+j)) -
      jointEnergy (planeHistory n) k (axisCell (z+j)) =
      jointWork (planeHistory n) k (axisCell (z+j)) - (f (j+1) - f j) := by
    rw [jointStep]
    simp only [f,Nat.cast_add,Nat.cast_one,add_assoc]
    ring
  unfold rowTotal
  rw [← Finset.sum_sub_distrib,Finset.sum_congr rfl a,Finset.sum_sub_distrib,
    Finset.sum_range_sub]
  simp only [f,Nat.cast_add,Nat.cast_zero,add_zero]
  ring

end LightDeflection.Receiver
