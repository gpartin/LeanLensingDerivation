import Checks.MaxwellRay
import Checks.RadarMatch

noncomputable section
namespace LightDeflection.RayObserver
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic
open LightDeflection.MaxwellRay
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 800000

/- Operational audit of the first-order ray. No continuum limit of a
   broadband shot is assumed. Positive lateral points away from the lens. -/

/-- Clock ratio measured before the disturbance reaches the station. -/
def lapse (i : CubicSite) (s : ℝ) := 1 - Stage2.relativeDent s 0 i

theorem watch (p : Receiver.Shot) (i : CubicSite) {m : ℕ}
    (hm : 0 < m) (quiet : depth p.j + 2*(m:ℤ) ≤ depth i) :
    ∀ᶠ s : ℝ in 𝓝 0,
      Receiver.durationAt p i s m / Receiver.durationAt p i 0 m = lapse i s :=
  Receiver.clockRatio p i hm quiet

theorem lap0 (i : CubicSite) : lapse i 0 = 1 := by simp [lapse,Standard.zeroDent]

theorem lapseRate (i : CubicSite) :
    HasDerivAt (lapse i) (-(c19SliceKernel i / χref)) 0 :=
  ((Stage2.measured_point_response 0).2.1 i).const_sub 1

/-- The two receivers are matched in depth. The more strongly depressed
    clock ticks more slowly. The larger phase-speed change is on that
    same side for the selected mode, reversed on the other mode. -/
theorem ordering {B : ℤ} (hb : 0 < B) {i : CubicSite} (hi : i ≠ 0) (side : lateral i < B) :
    depth (mirror B i) = depth i ∧ B < lateral (mirror B i) ∧
    deriv (lapse i) 0 < deriv (lapse (mirror B i)) 0 ∧
    deriv (ModeIndex.phaseSpeed (mirror B i) carrier 1) 0 <
      deriv (ModeIndex.phaseSpeed i carrier 1) 0 ∧
    deriv (ModeIndex.phaseSpeed i BranchID.other (-1)) 0 <
      deriv (ModeIndex.phaseSpeed (mirror B i) BranchID.other (-1)) 0 := by
  refine ⟨sameDepth B i,?_,?_,ModeIndex.opposite BranchID.populated.1
    BranchID.populated.2 hb hi side⟩
  · simp [lateral,mirror] at side ⊢
    omega
  · rw [(lapseRate _).deriv,(lapseRate _).deriv]
    exact neg_lt_neg (div_lt_div_of_pos_right (greenOrder hb i side) (by norm_num))

/-- Static local reciprocal calibration on a baseline of label length d.
    v is the ranging signal and u is the timed signal in the same coordinates.
    Half the local round trip defines the length in signal-time units. -/
def radarLength (N d v : ℝ) := N * (2*d/v) / 2
def inferred (N d v u : ℝ) := radarLength N d v / (N * (d/u))

theorem localReading {N d v u : ℝ} (hN : 0 < N) (hd : 0 < d)
    (hv : 0 < v) (hu : 0 < u) :
    LeanMetric.rangeRatio (radarLength N d v) d = N^2/v^2 ∧
    inferred N d v u = u/v ∧ inferred N d v v = 1 := by
  refine ⟨LeanMetric.Optical.radar hv hd,?_,?_⟩ <;>
    unfold inferred radarLength <;> field_simp

/-- Ruling length and speed need separate measurements. Even if the
    wave goes faster per label, a local observer can infer a shorter range. -/
theorem shorter {N₁ N₂ d v₁ v₂ : ℝ} (hN₁ : 0 < N₁) (hN : N₁ < N₂)
    (hd : 0 < d) (hv₂ : 0 < v₂) (hv : v₂ < v₁) :
    radarLength N₁ d v₁ < radarLength N₂ d v₂ ∧
    inferred N₁ d v₁ v₁ = inferred N₂ d v₂ v₂ := by
  have hN₂ := hN₁.trans hN
  have hv₁ := hv₂.trans hv
  rw [(localReading hN₁ hd hv₁ hv₁).2.2,(localReading hN₂ hd hv₂ hv₂).2.2]
  refine ⟨?_,rfl⟩
  unfold radarLength
  apply div_lt_div_of_pos_right _ (by norm_num)
  exact (mul_lt_mul_of_pos_right hN (by positivity : 0 < 2*d/v₁)).trans
    (mul_lt_mul_of_pos_left (div_lt_div_of_pos_left (by positivity) hv₂ hv) hN₂)

/-- Source-off pitches are equal by reciprocal first arrivals. For the
    perturbed local calibration the two normalized ranging speeds may
    change independently. This is not a theorem that any particular
    echo is available in a nonuniform medium. -/
structure Station where
  site : CubicSite
  speed : Bool → ℝ → ℝ
  base : ∀ a, speed a 0 = 1
  smooth : ∀ a, DifferentiableAt ℝ (speed a) 0

def unitAt (A : Station) (a : Bool) (s : ℝ) :=
  radarLength (lapse A.site s) (RadarMatch.pitch a) (A.speed a s) / RadarMatch.pitch false

theorem unitBase (A : Station) (a : Bool) : unitAt A a 0 = 1 := by
  have e : RadarMatch.pitch a = RadarMatch.pitch false := by rw [RadarMatch.pitchEq,RadarMatch.pitchEq]
  have hp := RadarMatch.pitchPos false
  rw [unitAt,radarLength,A.base,lap0,e]
  field_simp

theorem unitRate (A : Station) (a : Bool) :
    HasDerivAt (unitAt A a) (-(c19SliceKernel A.site / χref) - deriv (A.speed a) 0) 0 := by
  have h := (hasDerivAt_const (0:ℝ) (2 * RadarMatch.pitch a)).div
    (A.smooth a).hasDerivAt (by rw [A.base];norm_num)
  have d := (((lapseRate A.site).mul h).div_const 2).div_const (RadarMatch.pitch false)
  convert d using 1
  · rfl
  · have e : RadarMatch.pitch a = RadarMatch.pitch false := by rw [RadarMatch.pitchEq,RadarMatch.pitchEq]
    have hp := RadarMatch.pitchPos false
    simp only [Pi.div_apply,e,lap0,A.base,zero_mul,zero_sub,one_pow,div_one,one_mul]
    field_simp
    ring

def tiltAt (F : ℝ → ℝ → ℝ) (L b z : ℝ) :=
  MaxwellRay.tangent carrier (deriv (fun x => F x z) b)
    (-ClockBend.factor * ticks L z * deriv (fun x => dent x z) b)

def direction (A : Station) (F : ℝ → ℝ → ℝ) (L b z s : ℝ) :=
  Real.arctan (unitAt A true s * tiltAt F L b z s / unitAt A false s)

theorem directionRate (A : Station) (F : ℝ → ℝ → ℝ) (L b z : ℝ) :
    HasDerivAt (direction A F L b z) (detector F L b z) 0 :=
  measured (unitRate A true) (unitRate A false) (unitBase A true) (unitBase A false) F L b z

def observed (A B : Station) (F : ℝ → ℝ → ℝ) (L b s : ℝ) :=
  b/mu * (direction A F L b (-L) s - direction B F L b L s)

theorem turnRate (A B : Station) (F : ℝ → ℝ → ℝ) (L b : ℝ) :
    HasDerivAt (observed A B F L b)
      (b/mu * (detector F L b (-L) - detector F L b L)) 0 :=
  ((directionRate A F L b (-L)).sub (directionRate B F L b L)).const_mul (b/mu)

/-- Independently calibrated endpoints, with parallel reference axes.
    The output is the angle derivative, not a phase speed. -/
theorem measuredLimit (A B : ℝ → Station) {F : ℝ → ℝ → ℝ → ℝ}
    (h : ∀ L, Ray (F L) L) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun L => deriv (observed (A L) (B L) (F L) L b) 0) atTop (𝓝 coefficientIn) ∧
    coefficientIn < 0 := by
  refine ⟨(rayLimit h hb).congr ?_,MaxwellRay.sign⟩
  intro L
  exact (turnRate _ _ _ _ _).deriv.symm

theorem finiteSign (A B : Station) {L b : ℝ} (hl : 0 < L) (hb : 0 < b) :
    deriv (observed A B (wave L) L b) 0 =
      coefficientIn * (L / dist b L) ∧ deriv (observed A B (wave L) L b) 0 < 0 := by
  have e : deriv (observed A B (wave L) L b) 0 =
      coefficientIn * (L / dist b L) := by
    rw [(turnRate _ _ _ _ _).deriv]
    change MaxwellRay.inward L b = _
    rw [MaxwellRay.inward,headingLaw hb,headingLaw hb,(LeanMetric.Rays.incoming _ _ _ _).2,
      LeanMetric.Rays.exitHeading]
    have hm := mu_pos
    unfold coefficientIn dist
    field_simp
    ring
  refine ⟨e,?_⟩
  rw [e]; exact mul_neg_of_neg_of_pos MaxwellRay.sign (div_pos hl (dist_pos hb L))

/-- Independent wavefront check. A positive derivative means that the phase
    increment increases toward the outside. For exp(i(kD-y n)), divide
    by the positive rotating frequency to get the crest time shift. -/
theorem crest {L b : ℝ} (hl : 0 < L) (hb : 0 < b) :
    0 < deriv (fun x => wave L x L / carrier) b := by
  have hr := dist_pos hb L
  have hm := mu_pos
  have hv := vpos
  have hy : 0 < carrier := BranchID.populated.1.1
  have hD : HasDerivAt (fun x => dist x L) (b / dist b L) b := by
    convert (((hasDerivAt_id' b).pow 2).add_const (L^2)).sqrt
      (show b^2+L^2 ≠ 0 by positivity) using 1
    · rfl
    simp [dist,Pi.pow_apply]; ring
  have dg := (hasDerivAt_const b mu).div hD hr.ne'
  have slope := ((LightDeflection.gradient (net carrier) mu L L hb).2.add
    (dg.const_mul (drag carrier * ticks L L))).div_const carrier
  have hI : localSlope carrier < 0 :=
    mul_neg_of_pos_of_neg (show 0 < χref by norm_num)
      (ModeIndex.signs BranchID.populated.1 BranchID.populated.2).1
  have hs := PulseComparison.stiff carrier
  have hg : 0 ≤ drag carrier :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hs) (by linarith : 0 ≤ PulseComparison.stiffness carrier))
      ClockBend.factorPos.le
  have eq : HasDerivAt (fun x => wave L x L / carrier)
      ((2*mu*L/(b*dist b L)) *
      (-localSlope carrier + drag carrier / PulseComparison.velocity carrier * (L^2/dist b L^2))
      / carrier) b := by
    convert slope using 1
    · rfl
    · rw [LeanMetric.Rays.exitHeading]
      change _ = (-(2 * net carrier * mu / b) * (L / dist b L) +
        drag carrier * ticks L L * ((0 * dist b L - mu * (b / dist b L)) / dist b L ^ 2)) / carrier
      unfold net ticks
      field_simp
      simp only [dist_sq]
      ring
  rw [eq.deriv]
  exact div_pos (mul_pos (by positivity)
    (add_pos_of_pos_of_nonneg (neg_pos.mpr hI) (by positivity))) hy

/-- A change of zero time can give either sign to an absolute one-way
    timing comparison without affecting the reciprocal reading. -/
theorem offset (side : Bool) (k : ℕ) (out back target : ℝ) :
    ∃ δ : ℝ, out + δ = target ∧ ((out+δ)+(back-δ))/2 = (out+back)/2 ∧
      RadarMatch.range side k 0 δ = RadarMatch.range side k 0 0 := by
  refine ⟨target-out,by ring,by ring,?_⟩
  rw [RadarMatch.reciprocal,RadarMatch.reciprocal]

/-- A changing comparison of directions is additive. Calibration of
    lengths and durations alone cannot exclude this error. The reference
    axes below rotate by zero at zero source strength. -/
def inFrame (A B : Station) (F : ℝ → ℝ → ℝ) (L b u v s : ℝ) :=
  b/mu * ((direction A F L b (-L) s - u*s) - (direction B F L b L s - v*s))

theorem orientation (A B : Station) (F : ℝ → ℝ → ℝ) (L b u v : ℝ) :
    deriv (inFrame A B F L b u v) 0 =
      deriv (observed A B F L b) 0 + b/mu * (v-u) := by
  have d := hasDerivAt_id' (0:ℝ)
  have g := (((directionRate A F L b (-L)).sub (d.const_mul u)).sub
    ((directionRate B F L b L).sub (d.const_mul v))).const_mul (b/mu)
  have h : deriv (inFrame A B F L b u v) 0 = _ := g.deriv
  rw [h,(turnRate _ _ _ _ _).deriv]
  ring

theorem frameAmbiguity (A B : Station) (F : ℝ → ℝ → ℝ) (L : ℝ) {b : ℝ}
    (hb : 0 < b) (target : ℝ) :
    ∃ v, deriv (inFrame A B F L b 0 v) 0 = target := by
  refine ⟨(target - deriv (observed A B F L b) 0) * mu / b,?_⟩
  rw [orientation]
  have hm := mu_pos
  field_simp
  ring

open LightDeflection.Dynamic.Flyby
open RadarMatch (clock start First stamp)

def runAt (r L : ℕ) (s : ℝ) := lit (Modes.setup (start r L)) s
def arrivalTime (r L : ℕ) (s : ℝ) := stamp (runAt r L s) (clock r)

/-- Actual timestamp for the very first nonzero disturbance, in a
    fixed finite shot. Arbitrarily weak arrivals count. -/
theorem front (r L : ℕ) :
    ∀ᶠ s : ℝ in 𝓝 0, First (runAt r L s) (clock r) L ∧
      arrivalTime r L s = Wave.tick * L * (rad s (clock r) / 19) ∧
      arrivalTime r L s = L * Receiver.firstGap * lapse (clock r) s ∧
      0 < lapse (clock r) s := by
  have e := Receiver.cleanTicks (ObserverAudit.stationShot (start r L)) (clock r) L
    (by change depth (start r L) + _ ≤ _; rw [RadarMatch.startDepth,RadarMatch.clockDepth];omega)
  have h := (lapseRate (clock r)).continuousAt.eventually
    (lt_mem_nhds (show 0 < lapse (clock r) 0 by rw [lap0];norm_num))
  filter_upwards [RadarMatch.liveArrival r L,e,Stage2.point_histories,h] with s a t p v
  have u : arrivalTime r L s = Wave.tick * L * (rad s (clock r) / 19) := by
    rw [arrivalTime,runAt,RadarMatch.timeOf a]
    exact t
  refine ⟨a,u,?_,v⟩
  have c : V37CycleClockLoad.clock (Stage2.bodyHistory c19SliceKernel s 0) (clock r) =
      rad s (clock r) / 19 := (p.2 0).2.1 (clock r)
  rw [u,Receiver.firstGap,lapse,Stage2.relativeDent,Stage2.bodyDent,c,sub_sub_cancel]
  field_simp

/-- Counterexample to inferring a changed travel layer from raw timestamps.
    These are two translated launches, not the edges of one pulse. -/
theorem timingTrap (r : ℕ) {L : ℕ} (hl : 0 < L) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, First (runAt r L s) (clock r) L ∧
      First (runAt (r+1) L s) (clock (r+1)) L ∧
      arrivalTime r L s < arrivalTime (r+1) L s ∧
      arrivalTime r L s / lapse (clock r) s =
        arrivalTime (r+1) L s / lapse (clock (r+1)) s := by
  have g := greenOrder (b:=2*(r:ℤ)+1) (by omega) (ClockBend.point r 0)
    (by simp [ClockBend.point,lateral]; omega)
  have c (k : ℕ) : ClockBend.point k 0 = clock k := by
    simp [ClockBend.point,RadarMatch.coords]
  rw [ClockBend.swap,← Nat.cast_add_one,c,c] at g
  filter_upwards [(front r L).filter_mono nhdsWithin_le_nhds,
    (front (r+1) L).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s a e hs
  refine ⟨a.1,e.1,?_,?_⟩
  · rw [a.2.1,e.2.1]
    have w : 0 < Wave.tick := by change (0:ℝ) < 1/19;norm_num
    apply mul_lt_mul_of_pos_left _ (by positivity)
    exact div_lt_div_of_pos_right
      (sub_lt_sub_left (mul_lt_mul_of_pos_left g (show 0 < s from hs)) χref) (by norm_num)
  · rw [a.2.2.1,e.2.2.1,mul_div_cancel_right₀ _ a.2.2.2.ne',
      mul_div_cancel_right₀ _ e.2.2.2.ne']


/-- A common reference direction, read through both instruments in the
    same physical configuration, removes even a source-dependent rotation.
    This does not assume that a source-off reading is such a reference. -/
theorem relativeFrame (A B : Station) (F : ℝ → ℝ → ℝ) (L b u v : ℝ)
    (refAngle : ℝ → ℝ) :
    (fun s => inFrame A B F L b u v s -
      b/mu * ((refAngle s - u*s) - (refAngle s - v*s))) =
       observed A B F L b := by
  funext s
  unfold inFrame observed
  ring

/-- Reuse the reference length conversion for both the impact and the
    1/r profile. Calibrating only one of them would rescale the result. -/
theorem matchedUnits (k : ℕ) (u v θ : ℝ) :
    RadarMatch.range true k u v / (RadarMatch.conversion * mu) * θ =
    latticeRadius (RadarMatch.clock k) / mu * θ := by
  rw [RadarMatch.profileUnits,mul_div_mul_left _ _ RadarMatch.conversionPos.ne']

#print axioms relativeFrame
#print axioms matchedUnits
#print axioms ordering
#print axioms localReading
#print axioms shorter
#print axioms measuredLimit
#print axioms finiteSign
#print axioms crest
#print axioms offset
#print axioms frameAmbiguity
#print axioms timingTrap

end LightDeflection.RayObserver
