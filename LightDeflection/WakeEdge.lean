import LightDeflection.WakeStep
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

theorem aheadQuiet (n N k : ℕ) (hn : 0 < n) (h : k ≤ N+1) (z : ℤ) (hz : 2*(N:ℤ) < z) :
    valueAt n k z = 0 := by
  cases k with
  | zero => exact (quietStart n z (by omega)).1
  | succ k => exact lineQuiet n k hn z (by omega)

theorem emptyExit (n N k : ℕ) (hn : 0 < n) (h : k < N) (z : ℤ) (hz : 2*(N:ℤ)+2 < z) :
    through n k z = 0 := by
  have e (a b : ℤ) (ha : 2*(N:ℤ) < a) (hb : 2*(N:ℤ) < b) :
      pairFlow n k a b = 0 := by
    simp [pairFlow,Carrier.flux,dotR,aheadQuiet n N k hn (by omega) a ha,
      aheadQuiet n N (k+1) hn (by omega) a ha,aheadQuiet n N (k+2) hn (by omega) a ha,
      aheadQuiet n N k hn (by omega) b hb,aheadQuiet n N (k+1) hn (by omega) b hb,
      aheadQuiet n N (k+2) hn (by omega) b hb]
  rw [through,e z (z-1) (by omega) (by omega),e z (z-2) (by omega) (by omega),
    e (z+1) (z-1) (by omega) (by omega)]
  ring

theorem planeContact (n N : ℕ) (hn : 0 < n) :
    leadC (testShot (2*N) n) N = valueAt n (N+1) (2*N) := by
  let D := 2*N
  let p := testShot D n
  have a : 2*N ≤ D*n := Nat.le_mul_of_pos_right _ hn
  have e : ∀ r, |p.station N r| + N ≤ ((D:ℤ)+3)*n := by
    intro r
    change |nose 0 N r| + N ≤ _
    rw [onAxis,add_mul]
    have b : 2*(N:ℤ) ≤ (D:ℤ)*n := by exact_mod_cast a
    fin_cases r <;> simp <;> omega
  have d : depth (p.station N) = 2*(N:ℤ) := by rw [p.rangeLaw,show depth p.j = 0 by rfl,zero_add]
  have t := congrFun (exactInside D n N _ e).2.2 0
  change leadC p N = valueAt n (N+1) (depth (p.station N)) at t
  rw [d] at t
  exact t

theorem planeFirst (n N : ℕ) (hn : 0 < n) :
    0 < Complex.normSq (valueAt n (N+1) (2*N)) := by
  rw [← planeContact n N hn]
  exact frontNonzero _ _

theorem planeLimit (n N : ℕ) (hn : 0 < n) (h : 0 < N) :
    Complex.normSq (valueAt n (N+1) (2*N)) ≤ ((1/20:ℝ)^N)^2 := by
  rw [← planeContact n N hn]
  apply sqCap
  let p := testShot (2*N) n
  have a := (p.firstBand h).2
  rw [show p.scale = 1 by norm_num [p,Shot.scale,testShot,exampleLaunch],mul_one] at a
  exact (le_add_of_nonneg_right (norm_nonneg (leadP p N))).trans a

end LightDeflection.Receiver
