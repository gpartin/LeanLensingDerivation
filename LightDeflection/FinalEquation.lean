import LightDeflection.EinsteinLaw

/-! Final weak-lensing equation in the framework's source normalization.

The angle convention is signed: positive means increasing transverse offset,
so a negative value is toward the source.  The repository has no separate G
and c symbols; `mu` is the measured coefficient corresponding to G/c^2.
-/
noncomputable section
namespace LightDeflection
open Filter Topology LeanEinstein LeanEinstein.Stage2
open scoped LeanEinstein.Stage2

def GOverCSq : ℝ := mu

theorem mu_normalization :
    mu = 1/(4*Real.pi*χref) := by
  have hD : (12*D:ℝ) ≠ 0 := by
    exact mul_ne_zero (by norm_num) (ne_of_gt background_interior.2.1)
  unfold mu
  field_simp [hD, Real.pi_ne_zero, ne_of_gt background_interior.2.1]

def signedDeflection (M b : ℝ) : ℝ := -4*(GOverCSq*M)/b
def inwardDeflectionMagnitude (M b : ℝ) : ℝ := 4*(GOverCSq*M)/b

theorem finalSignedEquation {M b : ℝ} (hM : 0 < M) (hb : 0 < b) :
    Filter.Tendsto (fun L : ℝ => deriv (angle 2 (mu*M) b L) 0) Filter.atTop
      (𝓝 (signedDeflection M b) : Filter ℝ) := by
  unfold signedDeflection GOverCSq
  exact distantEinsteinMass (M := M) (b := b) hM hb

theorem finalInwardMagnitude {M b : ℝ} (hM : 0 < M) (hb : 0 < b) :
    0 < inwardDeflectionMagnitude M b := by
  unfold inwardDeflectionMagnitude GOverCSq
  positivity [mu_pos]

theorem finalEquationInPhysicalNotation {M b : ℝ} (_hM : 0 < M) (_hb : 0 < b) :
    signedDeflection M b = -4*(GOverCSq*M)/b ∧
    inwardDeflectionMagnitude M b = 4*(GOverCSq*M)/b := by
  exact ⟨rfl,rfl⟩

/-! Closure theorem for the revised χ-observer framework.  The old ambient
outer-root branch remains separately audited; this theorem states the result
after the internally defined χ-calibrated observer-frame transformation. -/
theorem revisedFrameworkEinsteinLensing {M b : ℝ} (hM : 0 < M) (hb : 0 < b) :
    HasDerivAt einsteinIndexSq 4 0 ∧
    Filter.Tendsto (fun L : ℝ => deriv (angle 2 (mu*M) b L) 0) Filter.atTop
      (𝓝 (-4*(GOverCSq*M)/b) : Filter ℝ) := by
  exact ⟨einsteinIndexResponse, finalSignedEquation hM hb⟩

end LightDeflection
