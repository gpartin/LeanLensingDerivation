import LightDeflection.TipChain
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

theorem tipPair (p : Shot) (m : ℕ) (h : ‖leadP p m‖ ≤ ‖leadC p m‖) :
    ‖leadP p (m+1)‖ ≤ ‖leadC p (m+1)‖ ∧
      (3/722)*Complex.normSq (leadC p m) ≤ dotR (leadC p (m+1)) (leadC p m) := by
  have r := (environment.self_of_nhds.1.radius (m+1) (p.station (m+1))).2.le
  have u := safeTurn (inputCap p m h) (r.trans (by norm_num : (16:ℝ) ≤ 19))
  have a := stepTip p m
  have w := a.psi
  have v := a.chi
  rw [backStation] at w v
  unfold leadP leadC
  rw [w,v]
  exact u

theorem dominates (p : Shot) (m : ℕ) : ‖leadP p m‖ ≤ ‖leadC p m‖ := by
  induction m with
  | zero =>
    rw [leadP,seedMatter]
    simp
  | succ m ih => exact (tipPair p m ih).1

theorem frontNonzero (p : Shot) (m : ℕ) : 0 < Complex.normSq (leadC p m) := by
  apply Complex.normSq_pos.mpr
  have a := (spot p.a p.e p.F _ environment.self_of_nhds.1 m _
    (p.rangeLaw m) (p.litPath m)).1.signal
  change leadC p m ≠ 0 ∨ leadP p m ≠ 0 at a
  intro h
  have d := dominates p m
  rw [h,norm_zero] at d
  exact a.elim (fun t => t h) (fun t => t (norm_eq_zero.mp (le_antisymm d (norm_nonneg _))))

theorem firstTurn (p : Shot) (m : ℕ) :
    0 < dotR (leadC p (m+1)) (leadC p m) :=
  lt_of_lt_of_le (mul_pos (by norm_num) (frontNonzero p m)) (tipPair p m (dominates p m)).2

theorem frontDrop (p : Shot) (m : ℕ) :
    100 * Complex.normSq (leadC p (m+1)) ≤ Complex.normSq (leadC p m) := by
  have a := stepTip p m
  have u := (spot p.a p.e p.F _ environment.self_of_nhds.1 m _
    (p.rangeLaw m) (p.litPath m)).1
  have v : Live (p.run (m+1)) (back (p.station (m+1))) := by rw [backStation]; exact u
  have w := (transfer environment.self_of_nhds.1 a v).2
  rw [backStation] at w
  change ‖leadC p (m+1)‖ + ‖leadP p (m+1)‖ ≤ 1/20*(‖leadC p m‖ + ‖leadP p m‖) at w
  have z : 10*‖leadC p (m+1)‖ ≤ ‖leadC p m‖ := by
    linarith only [w,dominates p m,norm_nonneg (leadP p (m+1))]
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
  linarith only [pow_le_pow_left₀ (by positivity) z 2]

end LightDeflection.Receiver
