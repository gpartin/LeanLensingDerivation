import LightDeflection.BudgetFade
import LightDeflection.BudgetMeter
noncomputable section
namespace LightDeflection.Receiver
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000
open LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LightDeflection.EntranceTiming
open LightDeflection.PulseSpeed

def retained (n z : ℕ) :=
  stack (localStore n (76*n)) (upstreamCut (76*n)) (spanWidth (76*n) z)
def supplied (n z : ℕ) :=
  supply n (76*n) (upstreamCut (76*n)) (spanWidth (76*n) z)
def shortfall (n z : ℕ) :=
  retained n z + max 0 (other n (76*n) z) - supplied n z

theorem meterBudget (n z : ℕ) (hn : 2 ≤ n) (hz : 3 ≤ z) (le : z ≤ 4*n) :
    actualCut n z + retained n z - supplied n z = available n (76*n) := by
  rw [cutMatch n z hn le]
  exact exactBudget n _ _ hz

theorem stationPass (n z : ℕ) (hz : 3 ≤ z) :
    passes 76 n z ↔ shortfall n z < available n (76*n) := by
  have b : netCut n (76*n) z + retained n z - supplied n z = available n (76*n) :=
    exactBudget n _ _ hz
  rw [passes,directSum,shortfall,← b]
  rcases le_total 0 (other n (76*n) z) with h|h
  · rw [max_eq_right h]; constructor <;> intro u
    · linarith [u.2]
    · constructor <;> linarith
  · rw [max_eq_left h]; constructor <;> intro u
    · linarith [u.1]
    · constructor <;> linarith

theorem scaledBudget (z : ℕ → ℕ) (r : ∀ᶠ n in atTop, 3 ≤ z n ∧ z n ≤ 4*n) :
    Tendsto (fun n => pitchStep n * (actualCut n (z n) + retained n (z n) - supplied n (z n)))
      atTop (𝓝 0) := by
  have h := (meshSmall.mono_right nhdsWithin_le_nhds).mul availableLimit
  rw [zero_mul] at h
  apply h.congr'
  filter_upwards [r,eventually_ge_atTop 2] with n u hn
  rw [meterBudget _ _ hn u.1 u.2]

theorem supplyNeeded (z : ℕ → ℕ) (r : ∀ᶠ n in atTop, 3 ≤ z n ∧ z n ≤ 4*n)
    {c : ℝ} (hc : 0 < c) (flow : ∀ᶠ n in atTop, c ≤ pitchStep n * actualCut n (z n)) :
    ∀ᶠ n in atTop, c/2 < pitchStep n * supplied n (z n) := by
  filter_upwards [flow,(scaledBudget z r).eventually (gt_mem_nhds (half_pos hc))] with n u v
  have g : 0 ≤ retained n (z n) := by
    unfold retained stack localStore
    exact Finset.sum_nonneg fun _ _ => Carrier.positive _ _ _
  have s : 0 ≤ pitchStep n := by unfold pitchStep mesh; positivity
  change pitchStep n * (actualCut n (z n) + retained n (z n) - supplied n (z n)) < c/2 at v
  linarith only [u,v,mul_nonneg s g]

theorem bothStations {c : ℝ} (hc : c < 10)
    (gap : ∀ᶠ n in atTop, shortfall n (2*n) ≤ c ∧ shortfall n (4*n) ≤ c) :
    ∀ᶠ n in atTop, passes 76 n (2*n) ∧ passes 76 n (4*n) := by
  filter_upwards [gap,availableLimit.eventually_const_lt hc,eventually_ge_atTop 2] with n g h hn
  have a := (stationPass n (2*n) (by omega)).mpr (g.1.trans_lt h)
  have b := (stationPass n (4*n) (by omega)).mpr (g.2.trans_lt h)
  push_cast at a b
  exact ⟨a,b⟩

end LightDeflection.Receiver
