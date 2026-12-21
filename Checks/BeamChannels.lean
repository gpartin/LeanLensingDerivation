import Checks.MaxwellRay
import Checks.RefinedFlight
import Checks.CommonDirection

noncomputable section
namespace LightDeflection.BeamChannels
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic hiding ratio
open LightDeflection.Dynamic.Flyby hiding light
open LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.PulseSpeed LightDeflection.MaxwellReuse
open LightDeflection.PulseFlyby (Flight shot project energy turn)
open LightDeflection.OpticalReflection (wave scan screen link transfer)
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1300000

open LeanMetric (alpha beta circle)
open BranchID (light other)

/- Two instantaneous polarization coordinates. Unlike frequency filters, they
   span every sample, including returns and radiation at other pitches. -/
abbrev a := ratio light
abbrev b := ratio other

theorem gap : 0 < a ∧ a < 1/10 ∧ b < -40 := by
  obtain ⟨l,h⟩ := BranchID.populated
  exact ⟨(lowRatio l).1, by simpa only [show (0.1:ℝ) = 1/10 by norm_num] using ModeIndex.smallMix l, highRatio h⟩

def highPart (x y : ℂ) := ((a:ℂ)*x - y) / ((a:ℂ)-b)
def lowPart (x y : ℂ) := (y - (b:ℂ)*x) / ((a:ℂ)-b)

theorem reconstruct (x y : ℂ) :
    lowPart x y + highPart x y = x ∧
    (a:ℂ)*lowPart x y + (b:ℂ)*highPart x y = y := by
  have ne : (a:ℂ) - b ≠ 0 := sub_ne_zero.mpr (by
    exact_mod_cast (show a ≠ b by linarith [gap.1,gap.2.2]))
  unfold lowPart highPart
  constructor <;> field_simp <;> ring

/-- At the selected input pitch, the high polarization's share of the χ
    amplitude is strictly below one part in 401. This is not an energy share. -/
theorem input (j : CubicSite) (s : ℝ) (n : ℕ) (hn : n ≤ 1) :
    let X := (Modes.trace j s).u n
    let Y := (Modes.trace j s).v n
    let p := a/(a-b)
    0 < p ∧ p < 1/401 ∧ highPart X Y = (p:ℂ)*X ∧ lowPart X Y = (1-(p:ℂ))*X := by
  intro X Y p
  have v : Y = 0 := by
    unfold Y
    interval_cases n
    · exact (Modes.start j s).2.1
    · exact (Modes.start j s).2.2.2
  have pos : 0 < a-b := by linarith [gap.1,gap.2.2]
  have hi : highPart X Y = (p:ℂ)*X := by
    simp only [highPart,p,v,sub_zero,Complex.ofReal_div,Complex.ofReal_sub]
    ring
  refine ⟨div_pos gap.1 pos,(div_lt_iff₀ pos).mpr (by linarith [gap.2.1,gap.2.2]),hi,?_⟩
  linear_combination (reconstruct X Y).1 - hi

/-- Rotate Ψ to the χ frame using the reference rotations in BranchID.band.
    Both have their reference at layer one. -/
def align (n : ℕ) := alpha^n * star alpha * (beta * star beta^n)
def part (p : ℂ → ℂ → ℂ) (q : ℕ → Q) : Modes.Field :=
  fun n i => p ((q n).chi i 0) (align n * (q n).psi i 0)
def base (j : CubicSite) (p : ℂ → ℂ → ℂ) :=
  part p (fun n => PulseInteractions.frame j n 0)
def delta (j : CubicSite) (p : ℂ → ℂ → ℂ) : Modes.Field :=
  fun n => PulseInteractions.skew j (part p (PulseInteractions.rates j) n)

theorem rates (j : CubicSite) (n : ℕ) (i : CubicSite) :
    let x := fun s => PulseInteractions.frame j n s
    let u := PulseInteractions.rates j n
    ∀ p, p = lowPart ∨ p = highPart →
      HasDerivAt (fun s => p ((x s).chi i 0) (align n * (x s).psi i 0))
        (p (u.chi i 0) (align n * u.psi i 0)) 0 := by
  intro x u p hp
  have c := (PulseInteractions.native j n).1 i 0
  have d := ((PulseInteractions.native j n).2 i 0).const_mul (align n)
  rcases hp with rfl|rfl
  · exact (d.fun_sub (c.const_mul _)).div_const _
  · exact ((c.const_mul _).fun_sub d).div_const _

theorem split (j : CubicSite) :
    base j lowPart + base j highPart = wave (setup j) 0 ∧
    delta j lowPart + delta j highPart = (fun n i => PulseInteractions.dy j n i) := by
  constructor
  · funext n i
    exact (reconstruct ((PulseInteractions.frame j n 0).chi i 0)
      (align n * (PulseInteractions.frame j n 0).psi i 0)).1
  · funext n i
    simp only [Pi.add_apply,delta,PulseInteractions.dy,PulseInteractions.skew,part,
      ← add_div,sub_add_sub_comm,(reconstruct _ _).1]

theorem symmetric (S : Patch) (r : ℤ) (N : ℕ) (t : ℤ) (u v : Modes.Field) :
    scan S r N t u v = scan S r N t v u := by
  have e (n i j) : link u v n i j = link v u n i j := by
    simp [OpticalReflection.link,dotR,Complex.mul_re]
    ring
  simp only [OpticalReflection.scan,Flyby.plane,OpticalReflection.transfer,e]

variable (f : Flight) (j : CubicSite) (N : ℕ)

def channel (p q : ℂ → ℂ → ℂ) (t : ℤ) :=
  scan (screen (shot f N)) f.b N t (base j p) (delta j q)

def direct (t : ℤ) := channel f j N lowPart lowPart t + channel f j N highPart highPart t
def mixed (t : ℤ) := channel f j N highPart lowPart t + channel f j N lowPart highPart t

theorem receiver (hf : f.run = setup j) (hb : f.b = lateral j) (t : ℤ) :
    PulseFlyby.moment f N t = direct f j N t + mixed f j N t := by
  rw [PulseFlyby.nativeMoment,PulseFlyby.tandemFields f j N hf hb,hf,
    ← (split j).1,← (split j).2,OpticalReflection.scanAdd,symmetric,
    OpticalReflection.scanAdd,symmetric _ _ _ _ (base j lowPart + base j highPart),
    OpticalReflection.scanAdd]
  simp only [direct,mixed,channel,symmetric _ _ _ _ (delta j lowPart),
    symmetric _ _ _ _ (delta j highPart)]
  ring

theorem endpoints (hf : f.run = setup j) (hb : f.b = lateral j) (t : ℤ) :
    HasDerivAt (fun s =>
      BondCancellation.readChange (shot f N) t BondCancellation.finalPair s -
      BondCancellation.readChange (shot f N) t BondCancellation.first s)
      (direct f j N t + mixed f j N t) 0 := by
  rw [← receiver f j N hf hb]
  simp_rw [← BondCancellation.timeMoment]
  rw [PulseFlyby.nativeMoment]
  have h := (OpticalReflection.netSlope (shot f N) t).sub_const
    (Carrier.net f.run 0 N t (Flyby.offset f.b))
  rw [show BondCancellation.signal (shot f N) t = _ from
    funext (BondCancellation.planeLaw (shot f N) t)]
  exact h

def angle (g : ℤ → ℝ) := project f (fun t => g t / energy f N t)

theorem complete (hf : f.run = setup j) (hb : f.b = lateral j) :
    turn f N = angle f N (direct f j N) + angle f N (mixed f j N) := by
  rw [PulseFlyby.direct,PulseFlyby.integrate]
  simp only [receiver f j N hf hb,angle,PulseFlyby.project,add_div]
  ring

#print axioms input
#print axioms rates
#print axioms endpoints
#print axioms complete

/-- Reference advance of the interference of the high and low patterns. -/
def spin := (alpha * circle (-other)) * star (alpha * circle (-light))

theorem separated : spin - 1 ≠ 0 := by
  obtain ⟨l,h⟩ := BranchID.populated
  have ne : alpha*circle (-other) ≠ alpha*circle (-light) :=
    rotorNe (neg_lt_neg h.2.1) (neg_lt_neg (l.2.1.trans h.1))
      ((neg_neg_of_pos l.1).trans Real.pi_pos)
  have u : star (alpha * circle (-light)) * (alpha * circle (-light)) = 1 :=
    rotorUnit _
  intro bad
  apply ne
  calc
    _ = spin * (alpha * circle (-light)) := by rw [spin,mul_assoc,u,mul_one]
    _ = _ := by rw [sub_eq_zero.mp bad,one_mul]

/-- Use the same final aperture and final denominators even on a subinterval.
    Multiplying the low component by I reads the imaginary part of high * conj low. -/
def partialAngle (c : ℂ) (k : ℕ) :=
  angle f N (fun t =>
    scan (screen (shot f N)) f.b k t (base j highPart) (c • delta j lowPart) +
    scan (screen (shot f N)) f.b k t (delta j highPart) (c • base j lowPart))

def crossAt (n : ℕ) : ℂ :=
  ⟨partialAngle f j N 1 (n+1) - partialAngle f j N 1 n,
   partialAngle f j N Complex.I (n+1) - partialAngle f j N Complex.I n⟩

theorem signed :
    (∑ k ∈ Finset.range N, crossAt f j N k).re = angle f N (mixed f j N) := by
  have z : partialAngle f j N 1 0 = 0 := by
    simp [partialAngle,angle,PulseFlyby.project,OpticalReflection.scan,
      Flyby.plane,OpticalReflection.transfer]
  rw [Complex.re_sum]
  change (∑ k ∈ Finset.range N, (partialAngle f j N 1 (k+1) -
    partialAngle f j N 1 k)) = _
  rw [Finset.sum_range_sub,z,sub_zero]
  unfold partialAngle mixed channel
  simp only [one_smul,symmetric _ _ _ _ (delta j highPart)]

/-- Discrete summation by parts for an arbitrary changing pair. The correction
    is zero only when the observed cross response advances by the reference beat. -/
def defect (x : ℕ → ℂ) (n : ℕ) := x (n+1) - spin*x n

theorem beatIdentity (x : ℕ → ℂ) :
    (spin-1)*(∑ k ∈ Finset.range N, x k) =
      x N - x 0 - ∑ k ∈ Finset.range N, defect x k := by
  rw [← Finset.sum_range_sub x N,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by unfold defect; ring

/-- Use only data inside the record. The last defect cancels the
    would-be next sample algebraically, even without final clearance. -/
def tailData (x : ℕ → ℂ) :=
  if N = 0 then 0 else spin * x (N-1) - x 0

theorem lastStep (x : ℕ → ℂ) :
    (spin-1)*(∑ k ∈ Finset.range N, x k) =
      tailData N x - ∑ k ∈ Finset.range (N-1), defect x k := by
  rw [beatIdentity]
  cases N with
  | zero => simp [tailData]
  | succ n =>
    rw [Finset.sum_range_succ]
    simp only [tailData,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,defect]
    ring

def remainder (x : ℕ → ℂ) :=
  (tailData N x - ∑ k ∈ Finset.range (N-1), defect x k)/(spin-1)

theorem exactTurn (hf : f.run = setup j) (hb : f.b = lateral j) :
    turn f N = angle f N (direct f j N) + (remainder N (crossAt f j N)).re := by
  rw [complete f j N hf hb,← signed,remainder,← lastStep,
    mul_div_cancel_left₀ _ separated]

/-- Keep cancellation across all four receivers before taking a norm. -/
def error (x : ℕ → ℂ) :=
  (‖tailData N x‖ + ‖∑ k ∈ Finset.range (N-1), defect x k‖) / ‖spin-1‖

theorem bound (hf : f.run = setup j) (hb : f.b = lateral j) :
    |turn f N - angle f N (direct f j N)| ≤ error N (crossAt f j N) := by
  rw [exactTurn f j N hf hb,add_sub_cancel_left]
  apply (Complex.abs_re_le_norm _).trans
  unfold remainder error
  rw [norm_div]
  exact div_le_div_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)

#print axioms exactTurn
#print axioms bound

/- Separate diagnostic using exactly the local MaxwellRay symbol.
   This is not the channel angle of the scattered pulse. -/
open LightDeflection.PulseComparison LightDeflection.ModeIndex
open LightDeflection.MaxwellRay (net drag localSlope share areaW bendScale)
open LeanMetric (radius0 pop0 reference_data reference_rotors dt)

theorem secondShell (d n q w p : ℝ) :
    MaxwellRay.shellRate other d n q w p = 0 ↔
    p - drag other*n*q + (w - drag other*d) / velocity other = net other * d := by
  have hs : 0 < stiffness other := by linarith [stiff other]
  have hk := MaxwellRay.kpos
  have ht : 0 < -2*speedWeight other := by
    linarith only [largeWeight BranchID.populated.2]
  have e : MaxwellRay.shellRate other d n q w p = 0 ↔
      p + w / velocity other = localSlope other * d + drag other*n*q := by
    unfold MaxwellRay.shellRate velocity localSlope drag share indexRate
    field_simp
    constructor <;> intro h <;> linear_combination -h
  rw [e,net]
  constructor <;> intro h <;> linear_combination h

theorem clockBounds : 0.028 < clockSlope ∧ 0.5 < Matter.C / Matter.S ∧
    ClockBend.factor < 0.59 := by
  have s : 0.8 < Matter.S := by nlinarith only [Matter.positiveS,Matter.Ssq,Matter.rangeU.1]
  have t : Matter.S < 1 := by nlinarith only [Matter.Ssq,Matter.rangeU.2]
  have c : 0.5 < Matter.C := by
    norm_num [Matter.C,Matter.H,Matter.M,Stage2.bath,Stage2.slope,Stage2.w]
  have g : Matter.H * Matter.g < 0.472 := by
    norm_num [Matter.H,Matter.g,Stage2.slope,Stage2.w]
  refine ⟨?_,(lt_div_iff₀ Matter.positiveS).mpr (by linarith),
    (div_lt_iff₀ Matter.positiveS).mpr (by linarith)⟩
  norm_num [clockSlope,Matter.H,Matter.g,Stage2.slope,Stage2.w]

theorem highDrive : 0.091*b^2 < ModeIndex.drive other ∧ ModeIndex.drive other < 0.18*b^2 := by
  have h : High other := BranchID.populated.2
  have v := Real.sin_pos_of_pos_of_lt_pi (by linarith [h.1,Real.pi_pos] : 0 < other) h.2.1
  have c := highCos h
  have s : 1 + Real.cos other ≤ Real.sin other := by
    nlinarith [Real.sin_sq_add_cos_sq other,Real.neg_one_le_cos other]
  have l : 1.64 < 1 - Real.cos other + Matter.C / Matter.S * Real.sin other :=
    by linarith only [s,c,mul_lt_mul_of_pos_right clockBounds.2.1 v]
  have r : 1 - Real.cos other + Matter.C / Matter.S * Real.sin other ≤ 2.8 :=
    by linarith only [Real.neg_one_le_cos other,Real.sin_le_one other,
      mul_lt_mul_of_pos_right rotorBounds.2.2.2 v]
  have x : 0.091 < deltaShift other := by
    unfold deltaShift
    nlinarith only [l,clockBounds.1]
  have y : deltaShift other < 0.174 := by
    unfold deltaShift
    nlinarith only [l,r,rotorBounds.1,rotorBounds.2.1]
  obtain ⟨u,w,d,e,m,k⟩ := materialBounds
  have n : b < 0 := by linarith [gap.2.2]
  have z : 1600 < b^2 := by nlinarith only [gap.2.2]
  change 0.091*b^2 < b^2 * deltaShift other - t₀ * (deltaA - 2*deltaM*b + deltaB*b^2) ∧
    b^2 * deltaShift other - t₀ * (deltaA - 2*deltaM*b + deltaB*b^2) < 0.18*b^2
  unfold t₀ dt
  constructor
  · linarith only [mul_lt_mul_of_pos_left x (sq_pos_of_neg n),w,
      mul_pos_of_neg_of_neg k n,mul_lt_mul_of_pos_right e (sq_pos_of_neg n),z]
  · nlinarith only [mul_lt_mul_of_pos_left y (sq_pos_of_neg n),u,
      mul_lt_mul_of_neg_right m n,mul_lt_mul_of_pos_right d (sq_pos_of_neg n),z,sq_nonneg (b+1)]

theorem highStiff : 0.6*b^2 < stiffness other ∧ stiffness other < 0.68*b^2 := by
  have z : 1600 < b^2 := by nlinarith only [gap.2.2]
  have n : b < 0 := by linarith [gap.2.2]
  have u : pop0-radius0*b < -15.4*b := by
    linarith only [gap.2.2,mul_lt_mul_of_neg_right (show radius0 < 15.2 by norm_num [radius0]) n,
      reference_data.2.2.2.1]
  have q : -15*b < pop0-radius0*b := by
    linarith only [reference_data.2.2.1,mul_lt_mul_of_neg_right (show 15 < radius0 by norm_num [radius0]) n]
  rw [stiffnessForm]
  change 0.6*b^2 < 1 + (pop0-radius0*b)^2/361 ∧ 1 + (pop0-radius0*b)^2/361 < 0.68*b^2
  constructor
  · nlinarith only [z,pow_lt_pow_left₀ q (by linarith) (by decide : (2:ℕ) ≠ 0)]
  · nlinarith only [z,pow_lt_pow_left₀ u (by linarith) (by decide : (2:ℕ) ≠ 0)]

theorem secondNet : 2.5 < net other ∧ net other < 52 := by
  have z : 1600 < b^2 := by nlinarith only [gap.2.2]
  have t : 0 < stiffness other := by linarith [stiff other]
  have k := MaxwellRay.kpos
  have den := mul_pos k t
  have u : 0 < -2 * speedWeight other := by linarith only [largeWeight BranchID.populated.2]
  have v : -2 * speedWeight other ≤ 2 + 2*b^2 := by
    unfold speedWeight
    linarith only [(imRange alpha reference_rotors.1 other).1,
      mul_le_mul_of_nonneg_left (imRange beta reference_rotors.2.1 other).1 (sq_nonneg b)]
  have g : 0 ≤ drag other ∧ drag other ≤ 0.59 := by
    have d : 0 ≤ share other := div_nonneg (sub_nonneg.mpr (stiff other)) t.le
    have e : share other ≤ 1 := (div_le_iff₀ t).mpr (by unfold areaW; linarith)
    exact ⟨mul_nonneg d ClockBend.factorPos.le,
      (mul_le_mul_of_nonneg_right e ClockBend.factorPos.le).trans (by linarith [clockBounds.2.2])⟩
  have eq : net other = (χref * ModeIndex.drive other -
      drag other * (-2 * speedWeight other)) / (slopeK * stiffness other) := by
    unfold net localSlope indexRate velocity
    rw [div_div_eq_mul_div,← mul_div_assoc,← sub_div]
  rw [eq]
  constructor
  · apply (lt_div_iff₀ den).mpr
    linarith only [z,highDrive.1,highStiff.2,mul_lt_mul_of_pos_right slopeBounds.2 t,
      mul_le_mul_of_nonneg_right g.2 u.le,v]
  · apply (div_lt_iff₀ den).mpr
    linarith only [z,highDrive.2,highStiff.1,mul_lt_mul_of_pos_right slopeBounds.1 t,
      mul_nonneg g.1 u.le]

def secondCoefficient := 2 * bendScale * net other

theorem opposite : MaxwellRay.coefficientIn < 0 ∧ 4 < secondCoefficient ∧
    secondCoefficient < 104 := by
  have k := MaxwellRay.kpos
  have l : 0.9 < bendScale := by
    apply (lt_div_iff₀ k).mpr
    unfold dt
    linarith [slopeBounds.2]
  have u : bendScale < 1 := by
    apply (div_lt_iff₀ k).mpr
    unfold dt
    linarith [slopeBounds.1]
  refine ⟨MaxwellRay.sign,?_,?_⟩ <;> unfold secondCoefficient <;>
    nlinarith only [l,u,secondNet.1,secondNet.2]

theorem secondLimit {r : ℝ} (hr : 0 < r) :
    Tendsto (fun L => r / mu * (-(bendScale *
      deriv (LightDeflection.angle (net other) mu r L) 0))) atTop (𝓝 secondCoefficient) := by
  have h := ((LightDeflection.distant (net other) mu r).const_mul bendScale).neg.const_mul (r / mu)
  have hm := mu_pos
  rw [show r / mu * -(bendScale * -(2 * net other * mu / r)) = secondCoefficient by
    unfold secondCoefficient; field_simp] at h
  exact h

/-- Test the shortcut of keeping the two uniform forward currents as fixed
    weights and discarding all cross terms. These are not receiver weights. -/
theorem fixedWeights {d : ℤ} (lo : 1 ≤ d) (hi : d ≤ 2) (n : ℕ) :
    let z := alpha*circle (-other)
    let w := alpha*circle (-light)
    let k := circle (-(d:ℝ)*pivot)
    let H := harmonic z k (z^n * amplitude other control n)
    let L := harmonic w k (w^n * amplitude light control n)
    (L * MaxwellRay.coefficientIn + H * secondCoefficient) / (L+H) < 3 := by
  intro z w k H L
  obtain ⟨p,q,_⟩ := BranchID.transport lo hi n
  change 0 < H at p
  change 36*H < L at q
  have t : 0 < L := by linarith
  apply (div_lt_iff₀ (add_pos t p)).mpr
  linarith only [q,p,mul_neg_of_pos_of_neg t opposite.1,
    mul_lt_mul_of_pos_left opposite.2.2 p]

#print axioms secondShell
#print axioms opposite
#print axioms secondLimit
#print axioms fixedWeights

theorem secondField {i : CubicSite} (hi : i ≠ 0) (n q w p : ℝ) :
    let F := MaxwellRay.coupled i other w p (-ClockBend.factor*n*q)
    F 0 = 0 ∧ (deriv F 0 = 0 ↔ p - drag other*n*q +
      (w - drag other*Matter.dclock i) / velocity other = net other * Matter.dclock i) := by
  dsimp only
  refine ⟨?_,by rw [(MaxwellRay.coupledRate hi _ _ _ _ _).deriv,secondShell]⟩
  obtain ⟨_,fa,fb,fm,fv⟩ := ModeIndex.start i other
  have o : dt^2 * symbol pivot = t₀ := by rw [pivot,launchSymbol]
  simp only [MaxwellRay.coupled,zero_mul,sub_zero,add_zero,fa,fb,fm,fv,o]
  have k : rowA other + 2*mix0*ratio other + rowB other*(ratio other)^2 = 0 := by
    obtain ⟨_,m,g⟩ := rowIdentities BranchID.populated.2.2.2.2.2
    rw [m,g]; ring
  unfold rowA rowB mix0 at k
  unfold PulseSpeed.a at k
  linear_combination k

/-- Both labels use the same clock-link correction and the same measured heading. -/
def phaseAt (y L r z : ℝ) :=
  correction (net y) mu r L z + drag y * ((z+L)/velocity y) * MaxwellRay.dent r z

theorem heading (y L r z : ℝ) (hr : 0 < r) :
    deriv (MaxwellRay.tangent y (deriv (fun x => phaseAt y L x z) r)
      (-ClockBend.factor*((z+L)/velocity y)*deriv (fun x => MaxwellRay.dent x z) r)) 0 =
      bendScale * LeanMetric.Rays.heading (net y) mu r L z := by
  have d := (LightDeflection.gradient (net y) mu L z hr).2.add
    ((MaxwellRay.dentAcross hr z).hasDerivAt.const_mul (drag y * ((z+L)/velocity y)))
  have e : deriv (fun x => phaseAt y L x z) r =
      LeanMetric.Rays.heading (net y) mu r L z +
        drag y * ((z+L)/velocity y) * deriv (fun x => MaxwellRay.dent x z) r := d.deriv
  rw [(MaxwellRay.tilt _ _ _).deriv,e]
  unfold drag; ring

open CommonDirection (Instrument indexAt)

/-- This is the measured response of the complete finite record. No isolated
    carrier coefficient or fixed power ratio is a premise. -/
theorem observed (ok : PulseFlyby.measurable f N) (hf : f.run = setup j)
    (hb : f.b = lateral j) (up : depth j < f.a) (U V : Instrument) :
    let u := ObserverAudit.heading (shot f N) (PulseFlyby.initial f N ok)
      RadarMatch.latScale RadarMatch.invScale
    let v := ObserverAudit.heading (shot f N) (PulseFlyby.finalSpan f N ok)
      RadarMatch.latScale RadarMatch.invScale
    Tendsto (fun s => CommonDirection.corrected j (indexAt j f.c) (indexAt j f.d)
      U V u v s / s) (𝓝[>] 0)
      (𝓝 (angle f N (direct f j N) + (remainder N (crossAt f j N)).re)) := by
  intro u v
  rw [← exactTurn f j N hf hb]
  exact (CommonDirection.registered f N ok j hf hb up U V).2.2.2.2

/-- Bound the discrepancy in profile units on the existing refinement. This
    transports the inequality, without assuming any limit or pulse width. -/
theorem refined (hb : f.b = lateral j) (r T : ℝ) (n : ℕ) :
    let g := RefinedFlight.flight f j hb n
    let i := RefinedFlight.site j n
    let k := RefinedFlight.cut n T
    let scale := (r / mu) / RefinedFlight.mesh n
    |FlightAudit.scaled (RefinedFlight.flight f j hb) RefinedFlight.cut RefinedFlight.mesh r T n -
      scale * angle g k (direct g i k)| ≤ |scale| * error k (crossAt g i k) := by
  intro g i k scale
  change |r / mu * (turn g k / RefinedFlight.mesh n) - _| ≤ _
  rw [show r / mu * (turn g k / RefinedFlight.mesh n) = scale * turn g k by
    unfold scale; ring,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (bound g i k rfl rfl) (abs_nonneg _)

#print axioms secondField
#print axioms heading
#print axioms observed
#print axioms refined

theorem firstMargin : MaxwellRay.coefficientIn < -0.15 := by
  have p : 7 < pop0 := by nlinarith only [Modes.base.1,Stability.bathRange.1,reference_data.2.2.1]
  have t : 5.4 < pop0 - radius0 * a := by
    linarith only [p,mul_lt_mul_of_pos_left gap.2.1 reference_data.1,
      show radius0 < 16 by norm_num [radius0]]
  have r : pop0 - radius0 * a < 10 := by
    linarith only [reference_data.2.2.2.1,mul_pos reference_data.1 gap.1]
  have low : 1.08 < stiffness light ∧ stiffness light < 1.3 := by
    rw [stiffnessForm]
    change 1.08 < 1+(pop0-radius0*a)^2/361 ∧ 1+(pop0-radius0*a)^2/361 < 1.3
    constructor <;> nlinarith only [t,r]
  have h : speedWeight light < -0.35 := by
    have x : a^2 < 0.01 := by nlinarith only [gap.1,gap.2.1]
    unfold speedWeight
    linarith only [x,lowIm BranchID.populated.1,
      mul_le_mul_of_nonneg_left (imRange beta reference_rotors.2.1 light).2 (sq_nonneg a)]
  have v : velocity light < 0.2 := by
    apply (div_lt_iff₀ (by linarith : 0 < -2*speedWeight light)).mpr
    linarith only [h,low.2,mul_lt_mul_of_pos_right slopeBounds.2
      (by linarith [low.1] : 0 < stiffness light)]
  have sh : 0.07 < share light := by
    apply (lt_div_iff₀ (by linarith [low.1] : 0 < stiffness light)).mpr
    unfold areaW
    linarith [low.1]
  have cf : 0.4 < ClockBend.factor := by
    apply (lt_div_iff₀ Matter.positiveS).mpr
    have u : Matter.S < 1 := by nlinarith only [Matter.Ssq,Matter.rangeU.2]
    linarith only [u,show 0.4 < Matter.H * Matter.g by
      norm_num [Matter.H,Matter.g,Stage2.slope,Stage2.w]]
  have m : 0.1 < drag light / velocity light := by
    apply (lt_div_iff₀ MaxwellRay.vpos).mpr
    unfold drag
    nlinarith only [sh,cf,v]
  have g : net light < -0.1 := by
    have x : localSlope light < 0 := mul_neg_of_pos_of_neg (by norm_num)
      (ModeIndex.signs BranchID.populated.1 BranchID.populated.2).1
    unfold net
    linarith
  have l : 0.9 < bendScale := by
    apply (lt_div_iff₀ MaxwellRay.kpos).mpr
    unfold dt
    linarith [slopeBounds.2]
  change 2 * bendScale * net light < -0.15
  nlinarith only [g,l]

theorem strongerInput (n : ℕ) :
    48*‖amplitude other control n‖ < ‖amplitude light control n‖ := by
  have h : High other := BranchID.populated.2
  have l : Low light := BranchID.populated.1
  have p := largeWeight h
  obtain ⟨w,v⟩ := smallWeight l
  have d := Complex.abs_im_le_norm (alpha*circle (-light)-vac)
  rw [Complex.sub_im] at d
  have t : 0.6 < ‖alpha*circle (-light)-vac‖ := by
    linarith only [(abs_le.mp d).1,lowIm l,phaseBounds.1]
  have g := norm_sub_le (alpha*circle (-other)) vac
  rw [labNorm,circleNorm] at g
  rw [controlValue h.2.2.2.2 0 0,controlValue l.2.2 0 0,
    initialSize other 0 0 0 (.inl rfl),initialSize light 0 0 0 (.inl rfl),
    abs_of_neg (show speedWeight other < 0 by linarith),abs_of_neg v]
  have x : ‖alpha*circle (-other)-vac‖ / -speedWeight other < 1/160 :=
    (div_lt_iff₀ (by linarith)).mpr (by linarith)
  have y : 0.3 < ‖alpha*circle (-light)-vac‖ / -speedWeight light :=
    (lt_div_iff₀ (by linarith)).mpr (by linarith)
  linarith only [x,y]

/-- The frozen, incoherent two-ray shortcut actually predicts outward. -/
theorem fixedDirection {d : ℤ} (lo : 1 ≤ d) (hi : d ≤ 2) (n : ℕ) :
    let z := alpha*circle (-other)
    let w := alpha*circle (-light)
    let k := circle (-(d:ℝ)*pivot)
    let H := harmonic z k (z^n * amplitude other control n)
    let L := harmonic w k (w^n * amplitude light control n)
    800 * H < L ∧ (L * MaxwellRay.coefficientIn + H * secondCoefficient) / (L+H) < 0 := by
  intro z w k H L
  have hp : 0 < H := (BranchID.transport lo hi n).1
  have e : k.im < 0 := by
    have r : (d:ℝ) = 1 ∨ (d:ℝ) = 2 := by exact_mod_cast (show d = 1 ∨ d = 2 by omega)
    change Real.sin (-(d:ℝ)*(Real.pi/3)) < 0
    rw [neg_mul,Real.sin_neg]
    apply neg_neg_of_pos
    apply Real.sin_pos_of_pos_of_lt_pi <;> rcases r with a|a <;> rw [a] <;> linarith [Real.pi_pos]
  have h : 800 * H < L := by
    have x := strongerInput n
    have y := norm_nonneg (amplitude other control n)
    have u : 2304*‖amplitude other control n‖^2 < ‖amplitude light control n‖^2 := by
      nlinarith only [x,y]
    have zn : -1 ≤ z.im := by simpa only [z,labNorm] using (abs_le.mp (Complex.abs_im_le_norm z)).1
    have wn : w.im < -0.36 := lowIm BranchID.populated.1
    unfold H L
    rw [harmonicFlux,harmonicFlux,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,
      norm_mul,norm_mul,norm_pow,norm_pow,show ‖z‖ = 1 from labNorm _,
      show ‖w‖ = 1 from labNorm _,one_pow,one_mul,one_mul,← mul_assoc]
    exact mul_lt_mul_of_neg_right (by
      linarith only [u,mul_le_mul_of_nonneg_left zn (sq_nonneg ‖amplitude other control n‖),
        mul_le_mul_of_nonneg_left wn.le (sq_nonneg ‖amplitude light control n‖),
        sq_nonneg ‖amplitude other control n‖]) e
  have lp : 0 < L := by linarith
  refine ⟨h,div_neg_of_neg_of_pos ?_ (add_pos lp hp)⟩
  linarith only [h,hp,mul_lt_mul_of_pos_left firstMargin lp,
    mul_lt_mul_of_pos_left opposite.2.2 hp]

#print axioms fixedDirection

end LightDeflection.BeamChannels
