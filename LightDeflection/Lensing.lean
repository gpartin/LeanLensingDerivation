import LightDeflection.SlowPhase
import LightDeflection.Passage
import LightDeflection.Detection
import LightDeflection.Pulse

noncomputable section
namespace LightDeflection.Boundary
open Filter Topology MeasureTheory

/-- Integrate the principal current from the joined profile itself. The
second argument is the squared projection of the incident unit trace. -/
def energyAt (g : ℝ → ℝ) (a c z : ℝ) :=
  ∫ t : ℝ, a * (-(deriv (fun s => right g c s z) t) * deriv (right g c t) z)

theorem measured {g v : ℝ → ℝ} (h : ∀ t, HasDerivAt g (v t) t)
    (a z : ℝ) {c : ℝ} (hc : 0 < c) :
    energyAt g a c z = captured v (a*through c) c z := by
  unfold energyAt captured record
  apply integral_congr_ae
  filter_upwards with t
  rw [exitFlux h hc]
  ring

/-- In the lossless normal-entry model, apply the two weak angle laws
to the energy fractions measured over the entire flash. This is an
angular mean of resolved components, with no post-entry transfer. -/
theorem fullFlash {g v : ℝ → ℝ} (h : ∀ t, HasDerivAt g (v t) t)
    (lit : 0 < ∫ t, (v t)^2) {z b L : ℝ} (hz : 0 < z) (hb : 0 < b) (hl : 0 < L) :
    let f := energyAt g (high F slow) (Real.sqrt F) z
    let l := energyAt g (low F slow) (Real.sqrt slow) z
    let w := l/(f+l)
    0 < f ∧ 0 < l ∧
    (1/Real.sqrt F)*z < (1/Real.sqrt slow)*z ∧
    0.3803 < w ∧ w < 0.3806 ∧
    deriv (angularMean (fun _ => w) mu b L) 0 < 0 ∧
    Tendsto (fun t => deriv (angularMean (fun _ => w) mu b t) 0)
      atTop (𝓝 (combined w * (mu/b))) ∧
    -0.755 < combined w ∧ combined w < -0.753 := by
  have hf : 0 < F := by linarith [data.1]
  simp only [measured h _ _ (Real.sqrt_pos.mpr hf),
    measured h _ _ (Real.sqrt_pos.mpr splitSpeeds.1)]
  obtain ⟨a,d,e,_⟩ := fullWindow v z lit
  have eq := e
  unfold fastPower slowPower at eq
  rw [eq]
  exact ⟨a,d,arrivals hz,(lens hb hl).2.2⟩

end LightDeflection.Boundary
