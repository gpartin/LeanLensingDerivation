import LightDeflection.MatchCount
import LightDeflection.MatchPower
import LightDeflection.MatchFade
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

/-- No contribution from a layer beyond the front of this update. -/
theorem stillPair (n k : ℕ) (hn : 0 < n) (z : ℤ) (h : 2*(k:ℤ) < z) :
    transC n k z = 0 ∧ transC n (k+1) z = 0 ∧
    transP n k z = 0 ∧ transP n (k+1) z = 0 := by
  have a := lineQuiet n k hn z h
  have b := transQuiet n k hn z h
  have e : transC n k z = 0 ∧ transP n k z = 0 := by
    cases k with
    | zero =>
      refine ⟨(quietStart n z (by omega)).1,?_⟩
      change (slabInput n 0).psi z 0 = 0
      simpa only [slabInput,ite_eq_right (not_le.mpr (by omega : 0 < z))] using
        (gravityAxial 0 0 0).2.2.1
    | succ k => exact ⟨lineQuiet n k hn z (by omega),transQuiet n k hn z (by omega)⟩
  exact ⟨e.1,a,e.2,b⟩

theorem frontRest (n N : ℕ) (hn : 0 < n) (h : 0 < N) :
    transC n N (2*N) = 0 ∧ transP n N (2*N) = 0 :=
  notYet n N N hn h le_rfl (2*N) le_rfl

theorem firstSmall (n m : ℕ) (hm : 0 < m) (r : m ≤ 2*n) :
    linePower n m m ≤ ((1/20:ℝ)^m)^2 := by
  rw [← powerExact (D:=76) r (by omega)]
  have a := (Shot.firstBand (testShot 76 n) hm).2
  rw [show (testShot 76 n).scale = 1 by norm_num [Shot.scale,testShot,exampleLaunch],mul_one] at a
  exact (powerBounds _ _ _).2.trans (pow_le_pow_left₀ (by unfold Shot.read size; positivity) a 2)

theorem pairNormSum (a b : ℂ) :
    Complex.normSq (b-a) + Complex.normSq (b+a) = 2*(Complex.normSq a+Complex.normSq b) := by
  simp [Complex.normSq_apply]
  ring

end LightDeflection.Receiver
