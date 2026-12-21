import LightDeflection.TipDominance
import LightDeflection.PlanarLine
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

open LeanEinstein.Stage2
open scoped LeanEinstein.Stage2

def tipAxis (p : Shot) (m : ℕ) := (p.run (m+1)).chi (p.station m) 2
def tipShift (p : Shot) (m : ℕ) :=
  tipAxis p m - (Stage2.history 0 (m+1)).chi (p.station m) 2

theorem axialDecay (p : Shot) (m : ℕ) :
    tipShift p m = Dynamic.gain ^ m * tipShift p 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have u := (stepTip p m).regulator
    rw [backStation] at u
    rw [pow_succ',mul_assoc,← ih]
    exact u

theorem axisNorm (p : Shot) (m : ℕ) :
    |‖tipAxis p m‖ - χref| ≤ (2/361:ℝ)^m * 35 := by
  have e (k) : ‖(Stage2.history 0 (k+1)).chi (p.station k) 2‖ = χref := by
    rw [(environment.self_of_nhds.2 (k+1) (p.station k)).1]
    simp [rad,radius]
  have h : ‖tipAxis p 0‖ ≤ 19 :=
    (spot p.a p.e p.F _ environment.self_of_nhds.1 0 _ (p.rangeLaw 0) (p.litPath 0)).1.small
  have z : ‖tipShift p 0‖ ≤ 35 := by
    unfold tipShift
    apply (norm_sub_le _ _).trans
    rw [e]
    linarith
  have t : |‖tipAxis p m‖ - χref| ≤ ‖tipShift p m‖ := by
    rw [← e m]
    exact abs_norm_sub_norm_le _ _
  rw [axialDecay,norm_mul,norm_pow,gainNorm] at t
  exact t.trans (mul_le_mul_of_nonneg_left z (by positivity))

theorem firstClock (n m : ℕ) (h : m ≤ 2*n) :
    let p := testShot 76 n
    tickPart p m 0 =
      Real.sqrt (‖leadC p m‖^2 + ‖tipAxis p m‖^2) / 361 := by
  intro p
  have e := planarClock n m 0 h (by omega)
  have u := (stationExact 76 n m m h (by omega)).2
  simp only [Nat.add_zero,← u,Complex.normSq_eq_norm_sq] at e
  rw [show p = testShot 76 n by rfl,e]
  unfold leadC tipAxis
  rw [show Wave.tick = 1/19 by rfl]
  ring

end LightDeflection.Receiver
