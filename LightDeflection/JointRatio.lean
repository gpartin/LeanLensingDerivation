import LightDeflection.JointAngle
import LightDeflection.JointProbe
noncomputable section
namespace LightDeflection.Joint
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000
open LightDeflection.Dynamic.Flyby LightDeflection.Matter

/-- One finite matched comparison. Scale factors are supplied by the
observer calibration, with the charge chart oriented inward. -/
structure Sample where
  x : Shot
  incoming : Span x
  outgoing : Span x
  positiveImpact : 0 < x.b
  upstream : incoming.hi < 0
  downstream : 0 < outgoing.lo
  p : Probe
  smoothChange : DifferentiableAt ℝ (change p) 0
  smoothAmount : DifferentiableAt ℝ (totalCharge p) 0
  impact : ℝ
  massScale : ℝ
  impactPos : 0 < impact
  scalePos : 0 < massScale

variable (a : Sample)

def optical (ω : ℝ) :=
  a.impact * lightRate a.x ω a.incoming a.outgoing

def material := a.massScale * bodyRate a.p

def lightSignal (s : ℝ) := a.impact * inward a.x a.incoming a.outgoing s
def matterSignal (s : ℝ) := a.massScale * (bodyMean a.p s - bodyMean a.p 0)

theorem signalSlopes (ω : ℝ) :
    HasDerivAt (lightSignal a) (optical a ω) 0 ∧
    HasDerivAt (matterSignal a) (material a) 0 :=
  ⟨(lightSlope a.x ω a.incoming a.outgoing).const_mul _,
    ((bodySlope a.p a.smoothChange a.smoothAmount).sub_const _).const_mul _⟩

theorem slopeQuotient {f : ℝ → ℝ} {d : ℝ} (h : HasDerivAt f d 0) (z : f 0 = 0) :
    Tendsto (fun s => f s / s) (𝓝[≠] 0) (𝓝 d) := by
  apply (hasDerivAt_iff_tendsto_slope.mp h).congr
  intro s
  rw [slope_def_field,z,sub_zero,sub_zero]

/-- A common differentiable strength conversion cancels, even if nonlinear. -/
theorem directRatio (ω : ℝ) (h : material a ≠ 0)
    {f : ℝ → ℝ} {d : ℝ} (z : f 0 = 0) (u : HasDerivAt f d 0) (nz : d ≠ 0) :
    Tendsto (fun s => lightSignal a (f s) / matterSignal a (f s)) (𝓝[≠] 0)
      (𝓝 (optical a ω / material a)) := by
  obtain ⟨l,m⟩ := signalSlopes a ω
  have x : HasDerivAt (lightSignal a ∘ f) (optical a ω * d) 0 :=
    HasDerivAt.comp 0 (by rw [z]; exact l) u
  have y : HasDerivAt (matterSignal a ∘ f) (material a * d) 0 :=
    HasDerivAt.comp 0 (by rw [z]; exact m) u
  have t := (slopeQuotient x (by simp [lightSignal,inward,z])).div
    (slopeQuotient y (by simp [matterSignal,z])) (mul_ne_zero h nz)
  rw [mul_div_mul_right _ _ nz] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have ne : s ≠ 0 := hs
  simp only [Pi.div_apply,Function.comp_apply,div_div_div_cancel_right₀ ne]

/-- No division by the matter response at finite cutoff is needed for this comparison. -/
theorem jointSlope (ω c : ℝ) :
    HasDerivAt (fun s => lightSignal a s - c * matterSignal a s)
      (optical a ω - c * material a) 0 :=
  (signalSlopes a ω).1.sub ((signalSlopes a ω).2.const_mul c)

end LightDeflection.Joint
