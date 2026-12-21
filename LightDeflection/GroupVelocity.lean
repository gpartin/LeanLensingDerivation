import LightDeflection.LowSheet
noncomputable section
namespace LightDeflection.PulseComparison
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic hiding ratio
open LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes hiding A B
open LightDeflection.PulseSpeed
open LightDeflection.MaxwellReuse

set_option maxHeartbeats 800000

def slopeK := dt^2 * (32*Real.sin pivot + 8*Real.sin (2*pivot))
def velocity (y : ℝ) := slopeK * stiffness y / (-2 * speedWeight y)

theorem slopeBounds : 0.095 < slopeK ∧ slopeK < 0.097 := by
  have r := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have u : 1.73 < Real.sqrt 3 ∧ Real.sqrt 3 < 1.74 := by
    constructor <;> nlinarith [Real.sqrt_nonneg 3]
  unfold slopeK dt pivot
  rw [Real.sin_two_mul,Real.sin_pi_div_three,Real.cos_pi_div_three]
  constructor <;> linarith

theorem derivativeRow (z : ℂ) (y : ℝ) :
    HasDerivAt (fun x : ℝ => LeanMetric.shift z (-x)) (-2*(z*circle (-y)).im) y := by
  have d := (hasDerivAt_id' y).neg
  convert (((d.cos.const_sub 1).const_mul z.re).add (d.sin.const_mul z.im)).const_mul 2 using 1
  all_goals first | rfl | (simp [Complex.mul_im,circle]; ring)

theorem speedLaw {k : ℝ → ℝ} {y : ℝ} (h : D t₀ y = 0) (j : speedWeight y < 0)
    (key : k y = pivot) (f : DifferentiableAt ℝ k y)
    (r : ∀ᶠ x in 𝓝 y, shell (symbol (k x)) (-x)) :
    0 < deriv k y ∧ (deriv k y)⁻¹ = velocity y := by
  let d := slopeK * deriv k y
  have dd : HasDerivAt (fun x => dt^2*symbol (k x)) d y := by
    simp_rw [diagonal]
    have s := f.hasDerivAt
    convert (((s.cos.const_sub 1).const_mul 32).add
      (((s.const_mul 2).cos.const_sub 1).const_mul 4)).const_mul (dt^2) using 1
    rw [key]
    unfold d slopeK
    ring
  have vd := derivativeRow alpha y
  have wd := derivativeRow beta y
  have z := (((vd.sub (dd.mul_const PulseSpeed.A)).mul (wd.sub (dd.mul_const PulseSpeed.B))).sub
    ((dd.mul_const PulseSpeed.M).pow 2)).unique ((hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq r)
  simp only [Pi.sub_apply,key,pivot,launchSymbol,Nat.cast_ofNat] at z
  change (-2*(alpha*circle (-y)).im-d*PulseSpeed.A)*rowB y+
    rowA y*(-2*(beta*circle (-y)).im-d*PulseSpeed.B)-2*mix0^1*(d*PulseSpeed.M)=0 at z
  obtain ⟨ne,m,g⟩ := rowIdentities h
  rw [m,g] at z
  have eq : -2*speedWeight y = slopeK * stiffness y * deriv k y := by
    apply mul_right_cancel₀ ne
    unfold d at z
    unfold stiffness speedWeight
    linear_combination z
  have a : 0 < slopeK * stiffness y :=
    mul_pos (by linarith [slopeBounds.1]) (by linarith [stiff y])
  have b : 0 < -2*speedWeight y := by linarith
  have p := pos_of_mul_pos_right (eq ▸ b : 0 < slopeK * stiffness y * deriv k y) a.le
  refine ⟨p,?_⟩
  rw [velocity,eq]
  rw [← div_div,div_self a.ne',one_div]

theorem lowSpeed {x : ℝ} (h : Low x) :
    0 < deriv lowPitch x ∧ (deriv lowPitch x)⁻¹ = velocity x :=
  speedLaw h.2.2 (smallWeight h).2 (lowLaw h).1 (lowLaw h).2.1 (lowLaw h).2.2

theorem highSpeed {y : ℝ} (h : High y) :
    0 < deriv pitch y ∧ (deriv pitch y)⁻¹ = velocity y :=
  speedLaw h.2.2.2.2 (by linarith [largeWeight h]) (branchLaw h).1
    (branchLaw h).2.1 (branchLaw h).2.2

end LightDeflection.PulseComparison
