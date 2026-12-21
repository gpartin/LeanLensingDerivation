import Checks.ClockFrequency
noncomputable section
namespace LightDeflection.OpticalValue
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic hiding ratio
open LightDeflection.Dynamic.Flyby hiding light
open LightDeflection.MaxwellReuse LightDeflection.PulseComparison LightDeflection.ModeIndex
open LightDeflection.MaxwellRay (net drag localSlope share areaW bendScale coefficientIn)
open LeanMetric (radius0 pop0 reference_data reference_rotors dt alpha beta circle)
open BranchID (light full)
open ClockFrequency (beat refPhase)
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1800000

/-- The phase measured against the local reference fixes the low-mode weights. -/
private theorem phases :
    0.45 < Real.sin (beat light) ∧ Real.sin (beat light) < 0.47 ∧
    0.63 < Real.cos light ∧ Real.cos light < 0.66 ∧
    0.75 < Real.sin light ∧ Real.sin light < 0.79 := by
  obtain ⟨l,h⟩ := ClockFrequency.lowCos
  have p := ClockFrequency.frequencyRange
  have e := Real.sin_pos_of_pos_of_lt_pi p.1 (p.2.1.trans p.2.2)
  have a : 0.45 < Real.sin (beat light) ∧ Real.sin (beat light) < 0.47 := by
    constructor <;> nlinarith only [e,l,h,Real.sin_sq_add_cos_sq (beat light)]
  have b : 0.922 < alpha.re ∧ alpha.re < 0.924 := by
    obtain ⟨_,_,_,_,u,v,_⟩ := reference_data
    unfold alpha LeanMetric.rotor dt
    simp only
    constructor <;> linarith
  have c : 0.38 < alpha.im ∧ alpha.im < 0.39 := by
    constructor <;> nlinarith only [alphaBounds.2.2.1,b.1,b.2,
      unitParts reference_rotors.1]
  have z : beat light + refPhase = light := sub_add_cancel _ _
  have r : Real.cos refPhase = alpha.re := by rw [← ClockFrequency.rotation.1]; rfl
  have i : Real.sin refPhase = alpha.im := by rw [← ClockFrequency.rotation.1]; rfl
  refine ⟨a.1,a.2,?_⟩
  rw [← z,Real.cos_add,Real.sin_add,r,i]
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith only [l,h,a.1,a.2,b.1,b.2,c.1,c.2]

private theorem pop : 7.9 < pop0 ∧ pop0 < 7.92 := by
  have s : 62.5 < Stage2.bath ∧ Stage2.bath < 62.6 := by
    norm_num [Stage2.bath,Stage2.slope,Stage2.w]
  constructor <;> nlinarith only [Modes.base.1,s.1,s.2,reference_data.2.2.1]

private theorem polarization : 0.020 < ratio light ∧ ratio light < 0.026 := by
  obtain ⟨_,_,l,h,u,v⟩ := phases
  have d : 0.59 < beta.re := by
    have g := reference_data.2.2.2.2.2.2.2
    unfold beta LeanMetric.rotor dt
    simp only
    linarith
  have e : beta.im < 0.81 := by
    nlinarith only [d,betaBounds.2,unitParts reference_rotors.2.1]
  have rb : -0.93 < rowB light ∧ rowB light < -0.79 := by
    simp only [rowB,PulseSpeed.b,LeanMetric.shift,Real.sin_neg,Real.cos_neg,
      PulseSpeed.t₀,dt,PulseSpeed.B,LeanMetric.m22,radius0]
    constructor <;> nlinarith only [l,h,u,v,d,e,betaBounds.1,betaBounds.2]
  have m : 0.020 < mix0 ∧ mix0 < 0.0204 := by
    unfold mix0 PulseSpeed.t₀ dt PulseSpeed.M LeanMetric.mix radius0
    constructor <;> linarith only [pop.1,pop.2]
  constructor <;> linarith only [(rowIdentities BranchID.populated.1.2.2).2.1,
    mul_lt_mul_of_pos_right rb.1 (lowRatio BranchID.populated.1).1,
    mul_lt_mul_of_pos_right rb.2 (lowRatio BranchID.populated.1).1,m.1,m.2]

private theorem stiffnessBounds : 1.156 < stiffness light ∧ stiffness light < 1.161 := by
  have z : 7.506 < pop0-radius0*ratio light ∧ pop0-radius0*ratio light < 7.62 := by
    unfold radius0
    constructor <;> linarith only [pop.1,pop.2,polarization.1,polarization.2]
  rw [stiffnessForm]
  constructor <;> nlinarith only [z.1,z.2]

private theorem linkBounds : 0.076 < drag light ∧ drag light < 0.082 := by
  obtain ⟨l,h⟩ := stiffnessBounds
  have t : 0 < stiffness light := by linarith
  have s : 0.134 < share light ∧ share light < 0.1388 := by
    unfold share areaW
    exact ⟨(lt_div_iff₀ t).mpr (by linarith),(div_lt_iff₀ t).mpr (by linarith)⟩
  have b : Matter.S < 0.81 := by
    have u : Matter.U < 0.65 := by
      norm_num [Matter.U,Matter.H,Matter.M,Stage2.bath,Stage2.w,Stage2.slope]
    nlinarith only [u,Matter.Ssq]
  have cf : 0.57 < ClockBend.factor := by
    apply (lt_div_iff₀ Matter.positiveS).mpr
    linarith only [b,show 0.463 < Matter.H * Matter.g by
      norm_num [Matter.H,Matter.g,Stage2.slope]]
  unfold drag
  constructor <;> nlinarith only [s.1,s.2,cf,BeamChannels.clockBounds.2.2]

private theorem forceBounds :
    -0.00142 < ModeIndex.drive light ∧ ModeIndex.drive light < -0.00124 := by
  obtain ⟨_,_,l,h,u,v⟩ := phases
  obtain ⟨a,b,c,d,e,g⟩ := materialBounds
  obtain ⟨p,q,z,t⟩ := rotorBounds
  have j : 0 < 1-Real.cos light + Matter.C / Matter.S * Real.sin light ∧
      1-Real.cos light + Matter.C / Matter.S * Real.sin light < 1.01 := by
    constructor <;> nlinarith only [l,h,u,v,z,t]
  have m : 0 < deltaShift light ∧ deltaShift light < 0.064 := by
    unfold deltaShift
    constructor <;> nlinarith only [j.1,j.2,p,q]
  have r : (ratio light)^2 < 0.00068 := by nlinarith only [polarization.1,polarization.2]
  unfold ModeIndex.drive PulseSpeed.t₀ dt
  constructor <;> nlinarith only [a,b,c,d,e,g,r,sq_nonneg (ratio light),
    polarization.1,polarization.2,m.1,m.2]

private theorem weightBounds : 0.898 < -2*speedWeight light ∧ -2*speedWeight light < 0.942 := by
  have r : (ratio light)^2 < 0.00068 := by nlinarith only [polarization.1,polarization.2]
  have x : (alpha*circle (-light)).im = -Real.sin (beat light) := by
    rw [← ClockFrequency.lab]; simp [circle]
  unfold speedWeight
  rw [x]
  obtain ⟨a,b⟩ := imRange beta reference_rotors.2.1 light
  constructor <;> linarith only [r,phases.1,phases.2.1,
    mul_le_mul_of_nonneg_left a (sq_nonneg (ratio light)),
    mul_le_mul_of_nonneg_left b (sq_nonneg (ratio light))]

/-- Signed coefficient in fractional clock-dent units, inward positive.
Both the material and link-rotation contributions are included. -/
theorem interval : -1.65 < coefficientIn ∧ coefficientIn < -1.44 := by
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
  have r : 0.11086 < slopeK * stiffness light ∧ slopeK * stiffness light < 0.11146 := by
    constructor <;> nlinarith only [sk.1,sk.2,stiffnessBounds.1,stiffnessBounds.2]
  have d : 0 < slopeK * stiffness light := by linarith only [r.1]
  have e : net light = (χref * ModeIndex.drive light -
      drag light * (-2 * speedWeight light)) / (slopeK * stiffness light) := by
    unfold net localSlope indexRate velocity
    rw [div_div_eq_mul_div,← mul_div_assoc,← sub_div]
  have u : -0.892 < net light ∧ net light < -0.7805 := by
    rw [e]
    refine ⟨(lt_div_iff₀ d).mpr ?_,(div_lt_iff₀ d).mpr ?_⟩ <;>
      nlinarith only [r.1,r.2,forceBounds.1,forceBounds.2,weightBounds.1,weightBounds.2,
        linkBounds.1,linkBounds.2]
  change -1.65 < 2*bendScale*net light ∧ 2*bendScale*net light < -1.44
  constructor <;> nlinarith only [u.1,u.2,k.1,k.2]

open CommonDirection

/-- The same interval for every allowed ray solution and aligned pair of
instruments on the Maxwell continuation. No scattering assumption is proved. -/
theorem measured {y : BranchID.Path → ℝ} (hy : ClockFrequency.Follows y)
    {r : ℕ} (hr : 0 < r) (k : ℕ) (A B : ℕ → Instrument)
    {F : ℝ → ℝ → ℝ → ℝ} (h : ∀ L, MaxwellRay.Ray (F L) L) :
    let C := 2 * bendScale * net (y full)
    Tendsto (fun L : ℕ => limUnder (𝓝[>] (0:ℝ)) (fun s =>
      rayRead (origin r k L) k (span k L) (A L) (B L)
        (F (CommonDirection.range L)) (CommonDirection.range L) (CommonDirection.range r) s / s))
      atTop (𝓝 C) ∧ -1.65 < C ∧ C < -1.44 ∧ C ≠ 4 := by
  rw [(ClockFrequency.identified hy).2.1]
  exact ⟨(distantSign hr k A B h).1,interval.1,interval.2,by
    change coefficientIn ≠ 4
    linarith only [interval.2]⟩

#print axioms measured

end LightDeflection.OpticalValue
