import LightDeflection.PushLink
import LightDeflection.BodyExtension
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

def mobility (a : ℝ) := 4*a^2*S/(19*361)
def fallScale (a : ℝ) := 4*a^2*H*g/361
def inverseResponse (a : ℝ) := (mobility a)⁻¹

def linkAccel (i j : CubicSite) (a p s : ℝ) :=
  2 * linkFlow i j a p s / (dose i s + dose j s)

theorem popZero (i : CubicSite) : pop 0 i = bath := by
  simp [pop,population,radius,K]

theorem linkBase (i j : CubicSite) (a p : ℝ) :
    linkAccel i j a p 0 / 19 = mobility a * p := by
  have hp := background_interior.1
  have r := Real.sq_sqrt hp.le
  have z := positiveS
  simp [linkAccel,linkFlow,dose,beatZero,popZero,pitchZero,strength,mobility]
  field_simp
  rw [r]
  ring

theorem mobile {a : ℝ} (h : a ≠ 0) : 0 < mobility a := by
  have := positiveS
  unfold mobility
  positivity

theorem loadContinuous (i : CubicSite) (hi : i ≠ 0) :
    DifferentiableAt ℝ (fun s => pop s i) 0 ∧ DifferentiableAt ℝ (dose i) 0 := by
  have d : DifferentiableAt ℝ (fun s => pop s i) 0 := by
    unfold pop population radius w
    fun_prop (disch := norm_num)
  exact ⟨d,d.mul (pitchSlope i hi).differentiableAt⟩

theorem linkResponse (i j : CubicSite) (hi : i ≠ 0) (hj : j ≠ 0) (a : ℝ) :
    HasDerivAt (linkAccel i j a 0) (fallScale a*(dclock j-dclock i)) 0 := by
  let k := fun s => -(2 * (strength a i s * strength a j s / 361)) / (dose i s + dose j s)
  have m (l) (hl : l ≠ 0) : DifferentiableAt ℝ (strength a l) 0 := by
    have d := (loadContinuous l hl).1.sqrt (show pop 0 l ≠ 0 by rw [popZero]; exact background_interior.1.ne')
    have v := (pitchSlope l hl).differentiableAt
    unfold strength
    fun_prop
  have nz : dose i 0 + dose j 0 ≠ 0 := by
    have := positiveS
    have hp := background_interior.1
    rw [dose,dose,popZero,popZero,pitchZero,pitchZero]
    positivity
  have dk : DifferentiableAt ℝ k 0 :=
    (((((m i hi).mul (m j hj)).div_const 361).const_mul 2).neg).div
      ((loadContinuous i hi).2.add (loadContinuous j hj).2) nz
  have e := dk.hasDerivAt.mul (beatRate i j hi hj 1).2
  convert e using 1
  · funext s
    simp [linkAccel,linkFlow,k]
    ring
  · have hp := background_interior.1
    have z := positiveS
    simp [k,beatZero,strength,dose,popZero,pitchZero,fallScale]
    field_simp
    ring_nf
    simp [Real.sq_sqrt hp.le]

theorem normalizedResponse {a : ℝ} (ha : a ≠ 0) :
    inverseResponse a * fallScale a = 19*H*g/S := by
  have := positiveS
  unfold inverseResponse mobility fallScale
  field_simp

end LightDeflection.Matter
