import Checks.OpticalValue
noncomputable section
namespace LightDeflection.ModeTarget
open LeanEinstein Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic hiding ratio
open LightDeflection.Dynamic.Flyby hiding light
open LightDeflection.MaxwellReuse LightDeflection.PulseComparison LightDeflection.ModeIndex
open LightDeflection.MaxwellRay (net drag localSlope share areaW bendScale coefficientIn)
open LeanMetric (radius0 pop0 reference_data reference_rotors dt alpha beta circle)
open BranchID (light other full)
open BeamChannels (secondCoefficient)
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1800000

private theorem rotor (y : ℝ) :
    χref * deltaShift y + 2 * ClockBend.factor * (beta*circle (-y)).im =
    2 * Matter.H * Matter.g := by
  have h : beta = (⟨Matter.C,Matter.S⟩ : ℂ) := by
    rw [← MaxwellRay.frozenBeta 0,Matter.tuned,Matter.turnZero,Matter.pitchZero]
  rw [h]
  simp only [Complex.mul_im,circle,Real.cos_neg,Real.sin_neg,deltaShift,clockSlope,ClockBend.factor]
  have nz := Matter.positiveS.ne'
  field_simp
  ring

def numerator (y : ℝ) := χref * ModeIndex.drive y + 2 * drag y * speedWeight y

theorem reduction (y : ℝ) :
    net y = numerator y / (slopeK * stiffness y) := by
  unfold numerator net localSlope indexRate velocity
  rw [div_div_eq_mul_div,← mul_div_assoc,← sub_div]
  ring

/-- Cancel the common rotation in the local and spatial terms. -/
theorem cancellation (y : ℝ) :
    numerator y = 2*Matter.H*Matter.g*(ratio y)^2 -
      χref*PulseSpeed.t₀*(deltaA - 2*deltaM*ratio y + deltaB*(ratio y)^2) +
      2*ClockBend.factor*((alpha*circle (-y)).im - speedWeight y / stiffness y) := by
  have hs : 0 < stiffness y := by linarith [stiff y]
  have eq : drag y = ClockBend.factor - ClockBend.factor / stiffness y := by
    unfold drag share areaW
    field_simp
  unfold numerator ModeIndex.drive
  rw [eq,← rotor y]
  unfold speedWeight
  ring

private theorem remBound :
    |2*ClockBend.factor*((alpha*circle (-other)).im - speedWeight other / stiffness other)| < 4 := by
  have s := BeamChannels.highStiff.1
  have r : ratio other < -40 := BeamChannels.gap.2.2
  have v : 1600 < (ratio other)^2 := by nlinarith
  change 0.6*(ratio other)^2 < stiffness other at s
  have hs : 0 < stiffness other := by linarith
  obtain ⟨a,b⟩ := imRange alpha reference_rotors.1 other
  obtain ⟨c,d⟩ := imRange beta reference_rotors.2.1 other
  have j : -2 < speedWeight other / stiffness other ∧ speedWeight other / stiffness other < 2 := by
    unfold speedWeight
    refine ⟨(lt_div_iff₀ hs).mpr ?_,(div_lt_iff₀ hs).mpr ?_⟩ <;>
      linarith only [v,s,a,b,mul_le_mul_of_nonneg_left c (sq_nonneg (ratio other)),
        mul_le_mul_of_nonneg_left d (sq_nonneg (ratio other))]
  have u : |(alpha*circle (-other)).im - speedWeight other / stiffness other| < 3 :=
    abs_lt.mpr (by constructor <;> linarith [j.1,j.2])
  rw [abs_mul,abs_of_pos (mul_pos (by norm_num) ClockBend.factorPos)]
  nlinarith only [u,ClockBend.factorPos,BeamChannels.clockBounds.2.2]

theorem upperBranch : 28 < secondCoefficient ∧ secondCoefficient < 32 := by
  have r : ratio other < -40 := BeamChannels.gap.2.2
  have z : 1600 < (ratio other)^2 := by nlinarith
  have w := sq_nonneg (ratio other)
  have sb : 0.63*(ratio other)^2 < stiffness other ∧ stiffness other < 0.66*(ratio other)^2 := by
    have v := reference_data.2.2.1
    have u := reference_data.2.2.2.1
    rw [stiffnessForm]
    unfold radius0
    constructor <;> nlinarith only [r,z,v,u]
  obtain ⟨a,b,c,d,e,g⟩ := materialBounds
  have f : 0.927 < 2*Matter.H*Matter.g ∧ 2*Matter.H*Matter.g < 0.928 := by
    norm_num [Matter.H,Matter.g,Stage2.slope]
  have num : 0.99*(ratio other)^2 < numerator other ∧ numerator other < 1.01*(ratio other)^2 := by
    rw [cancellation]
    unfold PulseSpeed.t₀ dt
    obtain ⟨i,j⟩ := abs_lt.mp remBound
    constructor <;> linarith only [a,b,i,j,z,
      mul_le_mul_of_nonneg_right f.1.le w,mul_le_mul_of_nonneg_right f.2.le w,
      mul_le_mul_of_nonneg_right c.le w,mul_le_mul_of_nonneg_right d.le w,
      mul_lt_mul_of_neg_right e (by linarith : ratio other < 0),
      mul_pos_of_neg_of_neg g (by linarith : ratio other < 0),sq_nonneg (ratio other + 1)]
  have sk : 0.0959 < slopeK ∧ slopeK < 0.096 := by
    have z := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    have r : 1.732 < Real.sqrt 3 ∧ Real.sqrt 3 < 1.7321 := by
      constructor <;> nlinarith [Real.sqrt_nonneg 3]
    unfold slopeK dt pivot
    rw [Real.sin_two_mul,Real.sin_pi_div_three,Real.cos_pi_div_three]
    constructor <;> linarith only [r.1,r.2]
  have k : 0.923 < bendScale ∧ bendScale < 0.9245 := by
    unfold bendScale dt
    exact ⟨(lt_div_iff₀ MaxwellRay.kpos).mpr (by linarith only [sk.2]),
      (div_lt_iff₀ MaxwellRay.kpos).mpr (by linarith only [sk.1])⟩
  have hs : 0 < stiffness other := by linarith [sb.1]
  have pos := mul_pos MaxwellRay.kpos hs
  have nn : 15.6 < net other ∧ net other < 16.8 := by
    rw [reduction]
    refine ⟨(lt_div_iff₀ pos).mpr ?_,(div_lt_iff₀ pos).mpr ?_⟩ <;>
      linarith only [num.1,num.2,z,sb.1,sb.2,mul_lt_mul_of_pos_right sk.1 hs,
        mul_lt_mul_of_pos_right sk.2 hs]
  unfold secondCoefficient
  constructor <;> nlinarith only [k.1,k.2,nn.1,nn.2]

theorem noPureMode {y : ℝ} (p : y ∈ Set.Icc 0 Real.pi) (root : BranchID.F full y = 0) :
    2 * bendScale * net y ≠ 4 := by
  rcases le_total y (Real.pi/2) with l|r
  · rw [← BranchID.lowOnly full ⟨p.1,l⟩ root]
    change coefficientIn ≠ 4
    linarith only [OpticalValue.interval.2]
  · rw [← BranchID.highOnly full ⟨r,p.2⟩ root]
    change secondCoefficient ≠ 4
    linarith only [upperBranch.1]

/-- Incoherent averaging only. The required share is inferred, not a
prediction of the scattering dynamics. -/
def needed := (4-coefficientIn)/(secondCoefficient-coefficientIn)

theorem target (p : ℝ) :
    (1-p)*coefficientIn + p*secondCoefficient = 4 ↔ p = needed := by
  have t : 0 < secondCoefficient - coefficientIn := by
    linarith only [upperBranch.1,OpticalValue.interval.2]
  rw [needed,eq_div_iff t.ne']
  constructor <;> intro h <;> linarith only [h]

theorem shareBounds : 0.16 < needed ∧ needed < 0.191 := by
  have t : 0 < secondCoefficient - coefficientIn := by
    linarith only [upperBranch.1,OpticalValue.interval.2]
  unfold needed
  refine ⟨(lt_div_iff₀ t).mpr ?_,(div_lt_iff₀ t).mpr ?_⟩ <;>
    linarith only [upperBranch.1,upperBranch.2,OpticalValue.interval.1,OpticalValue.interval.2]

/-- The target imposed on the effective index before any path integration. -/
theorem requiredSlope (y : ℝ) :
    2 * bendScale * net y = 4 ↔ net y = 5 * Real.sqrt 3 / 4 := by
  have eq : slopeK = dt^2 * (20*Real.sqrt 3) := by
    unfold slopeK pivot
    rw [Real.sin_two_mul, Real.sin_pi_div_three, Real.cos_pi_div_three]
    ring
  have d : 0 < dt := by norm_num [dt]
  rw [bendScale,eq]
  field_simp
  constructor <;> intro h <;> linarith only [h]

theorem comparison {d : ℤ} (lo : 1 ≤ d) (hi : d ≤ 2) (n : ℕ) :
    let z := alpha*circle (-other)
    let w := alpha*circle (-light)
    let k := circle (-(d:ℝ)*pivot)
    let H := Modes.harmonic z k (z^n * amplitude other MaxwellReuse.control n)
    let L := Modes.harmonic w k (w^n * amplitude light MaxwellReuse.control n)
    H / (L+H) < 1/801 ∧ 128 * (H / (L+H)) < needed := by
  intro z w k H L
  have a : 0 < H := (BranchID.transport lo hi n).1
  have b : 800*H < L := (BeamChannels.fixedDirection lo hi n).1
  have c : H/(L+H) < 1/801 := (div_lt_iff₀ (by linarith : 0 < L+H)).mpr (by linarith)
  exact ⟨c,by linarith only [c,shareBounds.1]⟩

#print axioms requiredSlope
#print axioms noPureMode
#print axioms target
#print axioms comparison

end LightDeflection.ModeTarget
