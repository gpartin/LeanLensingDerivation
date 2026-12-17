import LightDeflection.Inner

noncomputable section
namespace LightDeflection
open LeanMetric.Rays Filter Topology

/-- Normalized flux-weighted angular coefficient, w is the inner fraction. -/
def combined (w : ℝ) := (1-w)*(-2*eta)+w*(-2*innerEta)
def threshold := -eta/(1-2*eta)

theorem switches (w : ℝ) : combined w < 0 ↔ threshold < w := by
  have d : 0 < 1-2*eta := by linarith [outward]
  unfold combined threshold innerEta
  rw [div_lt_iff₀ d]
  constructor <;> intro h <;> linarith

theorem crossover : 0.01444 < threshold ∧ threshold < 0.01446 := by
  have d : 0 < 1-2*eta := by linarith [outward]
  unfold threshold
  rw [lt_div_iff₀ d,div_lt_iff₀ d]
  constructor <;> linarith [coefficient.1,coefficient.2]

theorem endpoints (w : ℝ) (hw : 0 ≤ w) (hu : w ≤ 1) :
    -2.02976 < combined w ∧ combined w < 0.02976 := by
  have h : -2*innerEta ≤ -2*eta := by linarith [innerCoefficient.2,coefficient.1]
  unfold combined
  constructor
  · nlinarith [innerCoefficient.1,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hu)]
  · nlinarith [coefficient.2,mul_le_mul_of_nonneg_left h hw]

/-- Allow even a source-dependent mode fraction. No derivative of the
fraction enters at zero since the undeflected angles both vanish. -/
def angularMean (w : ℝ → ℝ) (m b L s : ℝ) :=
  (1-w s)*angle eta m b L s + w s*angle innerEta m b L s

theorem meanRate (w : ℝ → ℝ) (hw : DifferentiableAt ℝ w 0) (m b L : ℝ) :
    deriv (angularMean w m b L) 0 = combined (w 0)*(m/b)*(L/dist b L) := by
  have h := (((hw.hasDerivAt.const_sub 1).mul (angleRate eta m b L)).add
    (hw.hasDerivAt.mul (angleRate innerEta m b L))).deriv
  have z (c : ℝ) : angle c m b L 0 = 0 := by simp [angle]
  rw [z,z,exitHeading,exitHeading] at h
  refine h.trans ?_
  unfold combined dist
  ring

theorem meanDistant (w : ℝ → ℝ) (hw : DifferentiableAt ℝ w 0) (m b : ℝ) :
    Tendsto (fun L => deriv (angularMean w m b L) 0) atTop (𝓝 (combined (w 0)*(m/b))) := by
  have h := ((distant eta m b).const_mul (1-w 0)).add
    ((distant innerEta m b).const_mul (w 0))
  have e : (1-w 0)*(-(2*eta*m/b)) + w 0 * (-(2*innerEta*m/b)) =
      combined (w 0)*(m/b) := by unfold combined; ring
  rw [e] at h
  apply h.congr'
  filter_upwards with L
  simp only [meanRate w hw,(angleRate _ _ _ _).deriv,exitHeading,combined,dist]
  ring

end LightDeflection
