import LightDeflection.TravelSign
import LightDeflection.TimeRule
import LightDeflection.KickSurvival
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

/-- Local sufficient conditions. They must be shown for the fixed launch. -/
def frequent (m : ℕ → ℕ) :=
  ∃ b c : ℝ, 0 < b ∧ 0 < c ∧ ∀ᶠ n in atTop, c ≤ activeFraction n (m n) b

theorem detected (m : ℕ → ℕ) (r : ∀ n, n ≤ m n ∧ m n ≤ 2*n) (h : frequent m) :
    sustained (fun n => afterAt 76 n (m n)) := by
  obtain ⟨b,c,hb,hc,w⟩ := h
  exact manyKicks m r hb hc w

theorem pulseRules (a : frequent (fun n => n)) (b : frequent (fun n => 2*n))
    (f : ∀ᶠ n in atTop, forwardTest n (2*n) 1 ∧ forwardTest n (4*n) 1)
    (s : stableTicks) (o : orderedTicks) :
    sustained (fun n => afterAt 76 n n) ∧ sustained (fun n => afterAt 76 n (2*n)) ∧
    (∀ᶠ n in atTop, passes 76 n (2*n) ∧ passes 76 n (4*n)) ∧
    (∀ᶠ n in atTop, 0 < legTime 76 n) ∧
    ∃ v : ℝ, 0 < v ∧ Tendsto (rawSpeed 76) atTop (𝓝 v) := by
  refine ⟨detected (fun n => n) (by intro n; omega) a,
    detected (fun n => 2*n) (by intro n; omega) b,?_,repeatable s o⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),f] with n hn h
  exact ⟨(directionTest n (2*n) (by omega) 1 zero_lt_one).mp h.1,
    (directionTest n (4*n) (by omega) 1 zero_lt_one).mp h.2⟩

end LightDeflection.Receiver
