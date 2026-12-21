import LightDeflection.MatchMix
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

theorem matchedKicks (n m k : ℕ) (hm : 0 < m) (r : m ≤ 2*n)
    (l : m ≤ k) (u : k < 76*n) :
    let p := testShot 76 n
    transverseForce n (2*m) true k = chiDrive (p.run (k+1)) (p.station m) ∧
    transverseForce n (2*m) false k = psiDrive (p.run (k+1)) (p.station m) := by
  intro p
  obtain ⟨a,b⟩ := drives
    (show Stage1.FreelyEvolves Wave.tick p.run from launched _ _ _ _ _)
    (priorEmpty p (Nat.zero_le m) hm) (priorEmpty p (by omega : 1 ≤ m) hm)
  have x := a.2.2 k
  have y := b.2.2 k
  obtain ⟨v,w⟩ := stationExact 76 n m k r u.le
  obtain ⟨v',w'⟩ := stationExact 76 n m (k+1) r u
  have t : (p.run k).psi (p.station m) = (lineRun n k).psi (2*m) ∧
      (p.run k).chi (p.station m) = (lineRun n k).chi (2*m) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact stationExact 76 n m j r (by omega)
  change (p.run (k+1)).psi (p.station m) = _ at v
  change (p.run (k+1)).chi (p.station m) = _ at w
  change (p.run (k+2)).psi (p.station m) = _ at v'
  change (p.run (k+2)).chi (p.station m) = _ at w'
  simp only [v,w,v',w',t.1,t.2] at x y
  have c : transverseForce n (2*m) true =
      restoringInput alpha (fun j => transC n j ↑(2*m:ℕ)) := (transverseRecurrence n (2*m)).1
  have d : transverseForce n (2*m) false =
      restoringInput beta (fun j => transP n j ↑(2*m:ℕ)) := (transverseRecurrence n (2*m)).2
  rw [c,d,show ((2*m:ℕ):ℤ) = 2*(m:ℤ) by omega]
  simp only [restoringInput,transC,transP,valueAt]
  constructor
  · linear_combination x
  · linear_combination y

theorem stepSize (n m k : ℕ) (hm : 0 < m) (r : m ≤ 2*n)
    (l : m ≤ k) (u : k < 76*n) :
    ‖springAt n (2*m) k + axisCorrection n (2*m) k‖ ≤
      radius0 * kickSize (testShot 76 n) m k := by
  obtain ⟨a,b⟩ := matchedKicks n m k hm r l u
  rw [← forceMatch,a,b]
  apply (norm_add_le ..).trans
  have t (s : ℝ) (hs : 0 < s) (w f : ℂ) (h : unit w) :
      ‖(s:ℂ) * (star w ^ (k+1)*f)‖ = s*‖f‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,norm_mul,norm_pow,
      norm_star,phaseNorm h,one_pow,one_mul]
  rw [t _ reference_data.1 _ _ reference_rotors.1,
      t _ reference_data.2.2.1 _ _ reference_rotors.2.1,kickSize,mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by linarith only [reference_data.2.2.2.1,show 8 < radius0 by norm_num [radius0]]) (norm_nonneg _))

end LightDeflection.Receiver
