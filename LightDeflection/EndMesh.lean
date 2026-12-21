import LightDeflection.EndTicks
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def meshPart (n r k : ℕ) := |tickDiff n (k/r) - tickDiff r (k/n)|

theorem endMesh (n r k : ℕ) (hn : 0 < n) (hr : 0 < r) (h : 74*n*r ≤ k) :
    meshPart n r k = |clockTail (testShot 76 n) n (76*n) (k/r) -
      clockTail (testShot 76 r) r (76*r) (k/n)| := by
  have l := (Nat.le_div_iff_mul_le hr).mpr h
  have u : 74*r ≤ k/n := (Nat.le_div_iff_mul_le hn).mpr (by rw [show 74*r*n=74*n*r by ring]; exact h)
  rw [meshPart,farEnds _ _ l,farEnds _ _ u,neg_sub_neg,abs_sub_comm]

theorem meshStop (n r : ℕ) (hn : 0 < n) (hr : 0 < r) :
    meshCost n r = pitchStep (n*r) * ∑ k ∈ Finset.range (75*n*r), meshPart n r k := by
  have l : 75*n*r ≤ 76*n*r := Nat.mul_le_mul_right r (by omega)
  have a : (∑ k ∈ Finset.Ico (75*n*r) (76*n*r), meshPart n r k) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have e := (Finset.mem_Ico.mp hk).1
    have u : 75*n ≤ k/r := (Nat.le_div_iff_mul_le hr).mpr e
    have w : 75*r ≤ k/n := (Nat.le_div_iff_mul_le hn).mpr (by rw [show 75*r*n=75*n*r by ring]; exact e)
    simp [meshPart,bothEnd n _ u,bothEnd r _ w]
  rw [Finset.sum_Ico_eq_sub _ l] at a
  rw [← sub_eq_zero.mp a]
  rfl

theorem endNecessary (n : ℕ) : nearEnd n ≤ adverse n := by
  rw [exactAdverse]
  exact le_add_of_nonneg_left (mul_nonneg (by unfold pitchStep PulseSpeed.mesh; positivity)
    (Finset.sum_nonneg fun _ _ => le_max_left _ _))

end LightDeflection.Receiver
