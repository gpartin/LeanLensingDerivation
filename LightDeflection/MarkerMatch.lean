import LightDeflection.MarkerShot
noncomputable section
namespace LightDeflection.Marker
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000
open LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LightDeflection.EntranceTiming
open LightDeflection.PulseSpeed LightDeflection.Receiver

theorem distanceFlip (n : ℕ) (s : ℝ) (i j : CubicSite) :
    Complex.normSq (Carrier.amp (sample n true s) 0 i - Carrier.amp (sample n true s) 1 j) =
    Complex.normSq (Carrier.amp (sample n false s) 1 i - Carrier.amp (sample n false s) 0 j) := by
  simp only [initialAmp n 0 (.inl rfl),initialAmp n 1 (.inr rfl),
    Bool.false_eq_true,ite_true,ite_false,Nat.cast_zero,Nat.cast_one,zero_mul,one_mul,sub_zero]
  split_ifs <;> try simp only [sub_zero,zero_sub,Complex.normSq_neg,toneUnit]
  rw [toneDiff,toneDiff,show -phase n i - (-phase n j - stepAngle n) =
    -(phase n i - stepAngle n - phase n j) by ring]
  simp only [Receiver.chord,Real.cos_neg]

theorem swapNorm (x y : ℂ) : Complex.normSq (x-y) = Complex.normSq (y-x) := by
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,norm_sub_rev]

theorem equalStart (n : ℕ) (s : ℝ) (i : CubicSite) :
    Carrier.energy (sample n true s) 0 i = Carrier.energy (sample n false s) 0 i := by
  have a (j l) : Complex.normSq (Carrier.amp (sample n true s) 1 j -
      Carrier.amp (sample n true s) 0 l) =
      Complex.normSq (Carrier.amp (sample n false s) 0 j - Carrier.amp (sample n false s) 1 l) :=
    (swapNorm _ _).trans ((distanceFlip n s l j).trans (swapNorm _ _))
  simp only [Carrier.energy,Nat.zero_add,Carrier.linkEnergy,a,distanceFlip]
  rw [swapNorm (Carrier.amp (sample n false s) 0 i) (Carrier.amp (sample n false s) 1 i)]
  simp only [add_comm]

theorem commonLayers (n : ℕ) (s : ℝ) (k : ℕ) (i : CubicSite) (h : 2*(k:ℤ) ≤ depth i) :
    same (sample n false s k) (sample n true s k) i ∧
    same (sample n false s (k+1)) (sample n true s (k+1)) i := by
  induction k generalizing i with
  | zero =>
    have t (m : ℕ) : same (Dynamic.join 0 (truncateWave (signal n false) (aperture 76 n) m)
          (Stage2.history s m)) (Dynamic.join 0 (truncateWave (signal n true) (aperture 76 n) m)
          (Stage2.history s m)) i := by
      by_cases b : depth i ≤ 0
      · have z : phase n i = 0 := by simp [phase,show depth i = 0 by omega]
        simp [same,Dynamic.join,truncateWave,signalAt,z]
      · simp [same,Dynamic.join,b]
    exact ⟨t 0,t 1⟩
  | succ k ih =>
    obtain ⟨u,v⟩ := ih i (by omega)
    refine ⟨v,?_⟩
    rw [forced (sampleFree n false s) k,forced (sampleFree n true s) k]
    apply locality _ u v
    intro d
    apply (ih (nb i d) ?_).2
    rw [stepDepth]
    have := (Dynamic.bounds d).1
    omega

theorem firstBlind (n m : ℕ) :
    let i := (testShot 76 n).station m
    0 < Complex.normSq (Carrier.amp (sample n false 0) (m+1) i) ∧
    ∀ k ≤ m, same (sample n false 0 (k+1)) (sample n true 0 (k+1)) i := by
  intro i
  refine ⟨frontNonzero (testShot 76 n) m,?_⟩
  intro k hk
  have z : depth i = 2*(m:ℤ) := by
    unfold i
    rw [Shot.rangeLaw]
    change 0 + _ = _
    ring
  exact (commonLayers n 0 k i (by omega)).2

end LightDeflection.Marker
