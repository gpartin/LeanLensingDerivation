import LightDeflection.JointMatter
import LightDeflection.CarrierHeading
noncomputable section
namespace LightDeflection.Joint
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000
open LightDeflection.Dynamic.Flyby LightDeflection.Matter

/-- A second experiment on exactly the point history used by lit.
The body preparation and its smoothness are inputs, not inferred from light. -/
structure Probe where
  body : ℝ → History
  patch : Patch
  chart : Shape
  start : ℕ
  count : ℕ
  duration : 0 < count
  valid : ∀ᶠ s in 𝓝 0, Dressed (body s) (Stage2.history s) patch ∧
    amount patch (body s) (Stage2.history s) ≠ 0

variable (p : Probe)

def bodyMean (s : ℝ) :=
  (∑ n ∈ Finset.range p.count, accel (Matter.center p.chart p.patch
    (p.body s) (Stage2.history s)) (p.start+n)) / (p.count:ℝ)

def ends (s : ℝ) :=
  endpointChange p.patch p.chart (p.body s) (Stage2.history s) p.start p.count / (p.count:ℝ)

theorem matchMean : bodyMean p =ᶠ[𝓝 0] ends p := by
  filter_upwards [p.valid] with s h
  unfold bodyMean ends
  rw [accumulatedBody h.1]

/-- Remove the charge normalization before differentiating. -/
def totalCharge (s : ℝ) := amount p.patch (p.body s) (Stage2.history s)
def change (s : ℝ) := totalCharge p s * ends p s

def bodyRate :=
  (deriv (change p) 0 - ends p 0 * deriv (totalCharge p) 0) / totalCharge p 0

theorem bodySlope (u : DifferentiableAt ℝ (change p) 0)
    (v : DifferentiableAt ℝ (totalCharge p) 0) :
    HasDerivAt (bodyMean p) (bodyRate p) 0 := by
  have nz : totalCharge p 0 ≠ 0 := p.valid.self_of_nhds.2
  have g : bodyMean p =ᶠ[𝓝 0] (fun s => change p s / totalCharge p s) := by
    filter_upwards [matchMean p,p.valid] with s a h
    have b : totalCharge p s ≠ 0 := h.2
    rw [a,change,mul_div_cancel_left₀ _ b]
  have d := u.hasDerivAt.div v.hasDerivAt nz
  apply HasDerivAt.congr_of_eventuallyEq _ g
  convert d using 1
  · unfold bodyRate
    rw [show change p 0 = totalCharge p 0 * ends p 0 from rfl]
    field_simp

end LightDeflection.Joint
