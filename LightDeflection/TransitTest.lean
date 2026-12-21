import LightDeflection.LaterPassage
import LightDeflection.TimedPassage
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

/-- A sufficient test on the fixed control, in scaled coordinate units.
All field and clock estimates are explicit hypotheses. -/
theorem transitTest {ε δ : ℝ} (he : 0 < ε)
    (budget : ∀ᶠ n in atTop, margins 76 n ε)
    (drift : Tendsto (fun n => lag 76 n (2*n) - lag 76 n n) atTop (𝓝 δ))
    (order : -firstGap < δ) :
    survives 76 (fun n => n) ε ∧ survives 76 (fun n => 2*n) ε ∧
    (∀ᶠ n in atTop, passes 76 n (2*n) ∧ passes 76 n (4*n)) ∧
    (∀ᶠ n in atTop, 0 < legTime 76 n) ∧
    Tendsto (rawSpeed 76) atTop (𝓝 (Real.sqrt 2 / (firstGap + δ))) ∧
    0 < Real.sqrt 2 / (firstGap + δ) := by
  obtain ⟨a,b,c⟩ := passageTest 76 (by decide) he budget
  exact ⟨a,b,c,(positiveLimit 76 drift order).2⟩

theorem shortRejected {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ¬ margins 2 n ε := by
  filter_upwards [shortWindowFails.eventually (gt_mem_nhds he),eventually_ge_atTop 2] with n h hn
  rintro ⟨_,⟨u,hu,_⟩,⟨v,hv,b⟩⟩
  exact (not_lt_of_ge (b.trans (bothFloors 2 n hn u v hu hv).2)) h

end LightDeflection.Receiver
