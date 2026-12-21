import LightDeflection.BudgetWave
import LightDeflection.BudgetLine
noncomputable section
namespace LightDeflection.Receiver
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000
open LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LightDeflection.EntranceTiming
open LightDeflection.PulseSpeed

def seam (e : ℝ) (z y : ℤ) := if z ≤ 0 then
    if y ≤ 0 then storedCost e ((z:ℝ)-y) else 1/2
  else if y ≤ 0 then 1/2 else 0

def unitCost (e : ℝ) :=
  337/2 * spreadCost e 0 + 6*storedCost e 0 + 16*storedCost e 1 + 2*storedCost e 2

theorem startValue (n k : ℕ) (hk : k = 0 ∨ k = 1) (z : ℤ) :
    valueAt n k z = if z ≤ 0 then tone (pitchStep n * z - k*stepAngle n) else 0 := by
  have e : lineRun n k = slabInput n k := by rcases hk with rfl|rfl <;> rfl
  by_cases u : z ≤ 0
  · simp only [valueAt,e,slabInput,ite_eq_left u,tone]
  · simpa only [valueAt,e,slabInput,ite_eq_right u] using (gravityAxial 0 k 0).1

theorem startLink (n : ℕ) (z y : ℤ) :
    Carrier.linkEnergy (valueAt n 0 z) (valueAt n 1 z)
      (valueAt n 0 y) (valueAt n 1 y) = seam (pitchStep n) z y := by
  simp only [startValue n 0 (.inl rfl),startValue n 1 (.inr rfl),Nat.cast_zero,Nat.cast_one,
    zero_mul,sub_zero,one_mul,seam]
  split_ifs with a b c
  · have h := (tonePair (pitchStep n) ((z:ℝ)-y) (pitchStep n*z)).1
    rw [show pitchStep n*z - pitchStep n*((z:ℝ)-y) = pitchStep n*y by ring] at h
    exact h
  all_goals norm_num [Carrier.linkEnergy,toneUnit]

theorem startStore (n : ℕ) (z : ℤ) :
    localStore n 0 z =
    let e := pitchStep n
    (if z ≤ 0 then 337/2 * spreadCost e 0 else 0) +
      (6*seam e z z + 8*(seam e z (z-1) + seam e z (z+1)) +
         seam e z (z-2) + seam e z (z+2)) := by
  have t : 337/2 * Complex.normSq (valueAt n 1 z - valueAt n 0 z) =
      if z ≤ 0 then 337/2 * spreadCost (pitchStep n) 0 else 0 := by
    rw [startValue n 1 (.inr rfl),startValue n 0 (.inl rfl)]
    split
    · simp [toneDiff,spreadCost,stepAngle]
    · simp
  have u := Receiver.layerSum (seam (pitchStep n) z) (rep z)
  rw [repDepth] at u
  have a (m i) : Carrier.amp (planeHistory n) m i = valueAt n m (depth i) := rfl
  simp only [localStore,Carrier.energy,a,repDepth,Nat.zero_add,startLink,u,t]

end LightDeflection.Receiver
