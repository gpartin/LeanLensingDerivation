import LightDeflection.Accumulated
noncomputable section
namespace LightDeflection.SharedShear
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.Joint LightDeflection.Accumulated
set_option maxHeartbeats 1600000

/-- The area part of the neighbor contribution to the χ kick, before
the directed bond weight and the common 2 h². -/
def coupling (x : Q) (i j : CubicSite) (k : Fin 3) :=
  -adj (x.psi i) (W x j) k / 361

def twist (x : Q) (i j : CubicSite) (k : Fin 3) :=
  Complex.I * ((ChargeReversal.spin j : ℂ) - ChargeReversal.spin i) * coupling x i j k

/-- Linear phase change of Ψ only. Used as a tangent, never as a launch. -/
def rotate (x : Q) (s : ℝ) : Q :=
  ⟨fun i k => (1 + (s:ℂ) * (Complex.I * ChargeReversal.spin i)) * x.psi i k, x.chi⟩

theorem relative (x : Q) (i j : CubicSite) (k : Fin 3) (s : ℝ) :
    coupling (rotate x s) i j k =
      star (1 + (s:ℂ) * (Complex.I * ChargeReversal.spin i)) *
      (1 + (s:ℂ) * (Complex.I * ChargeReversal.spin j)) * coupling x i j k := by
  fin_cases k <;> simp [coupling,rotate,adj,W,wedge] <;> ring

theorem phaseRate (x : Q) (i j : CubicSite) (k : Fin 3) :
    HasDerivAt (fun s => coupling (rotate x s) i j k) (twist x i j k) 0 := by
  have d (l : CubicSite) := (((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const
    (Complex.I * ChargeReversal.spin l)).const_add 1)
  simp_rw [relative]
  convert (((d i).star.mul (d j)).mul_const (coupling x i j k)) using 1
  simp [twist]
  left
  ring

/-- Contracting all three complex components against the local χ in
quadrature gives precisely the signed matter shear on this bond. -/
theorem contraction (x : Q) (i j : CubicSite) :
    -(∑ k, dotR (Complex.I * x.chi i k) (twist x i j k)) =
      -(1/361) * ∑ k, (ChargeReversal.spin j - ChargeReversal.spin i) *
        (star (W x i k) * W x j k).re := by
  simp [dotR,twist,coupling,adj,W,wedge,Fin.sum_univ_succ,
    Complex.mul_re,Complex.mul_im]
  ring

def currentProjection (x : Q) (D : Patch) :=
  ∑ i ∈ D, ∑ d : C19Neighbor,
    (Matter.inwardChart (nb i d) - Matter.inwardChart i) * c19Weight d *
      (-(∑ k, dotR (Complex.I * x.chi i k) (twist x i (nb i d) k)))

theorem projected (A : Patch) (w : History) (t : ℕ) :
    currentProjection (MixedOnset.packet A w 0 t) (reach A t) =
      ChargeReversal.shear A w t ChargeReversal.spin := by
  simp only [currentProjection,contraction,ChargeReversal.shear]

/-- Source-free coefficient of the explicitly growing relative rotor term. -/
def rate (r : Run) (n : ℕ) (i : CubicSite) :=
  let x := lit r 0 (n+1)
  (Wave.tick:ℂ)^2 * (2 * bonds i (fun j => twist x i j 0))

def phase (r : Run) : Modes.Field := fun n i => ((n+1:ℕ):ℂ) * rate r n i

theorem launchNull (r : Run) (i : CubicSite) : phase r 0 i = 0 := by
  have h (j : CubicSite) : W (lit r 0 1) j = 0 := by
    by_cases e : depth j ≤ r.c
    · simp [W,lit,packet,cross,evolve,Dynamic.join,e,source,prepared]
      funext k
      fin_cases k <;> simp [wedge]
    · have t := axialArea (gravityAxial 0 1 j)
      simpa [W,lit,packet,cross,evolve,Dynamic.join,e] using t
  simp [phase,rate,bonds,twist,coupling,h,adj]

/-- In the true force replace only the area part by its derivative
relative to the background rotation. Density and χ spring are retained. -/
def reduced (r : Run) (s : ℝ) (n : ℕ) (i : CubicSite) :=
  let x := lit r s (n+1)
  let y := lit r 0 (n+1)
  (Wave.tick:ℂ)^2 * (onC x i 0 + 2 * bonds i (fun j =>
    pullC x i j 0 - (s:ℂ) * ((n+1:ℕ):ℂ) * twist y i j 0))

theorem driveSplit (r : Run) (s : ℝ) (n : ℕ) (i : CubicSite) :
    reduced r s n i = OpticalReflection.drive r s n i - (s:ℂ) * phase r n i := by
  unfold reduced OpticalReflection.drive phase rate
  dsimp only
  rw [← Carrier.kickSplit,(decompose _ _ _).1]
  have diff (u v : CubicSite → ℂ) (c : ℂ) :
      bonds i (fun j => u j - c * v j) = bonds i u - c * bonds i v := by
    unfold bonds
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    ring
  rw [diff (fun j => pullC (lit r s (n+1)) i j 0)
    (fun j => twist (lit r 0 (n+1)) i j 0) ((s:ℂ) * ((n+1:ℕ):ℂ))]
  ring

def leftOver (r : Run) : Modes.Field := fun n i => deriv (fun s => reduced r s n i) 0

theorem actual (r : Run) : OpticalReflection.sensitivity r = phase r + leftOver r := by
  funext n i
  have d : DifferentiableAt ℝ (fun s => OpticalReflection.drive r s n i) 0 := by
    have e : (fun s => OpticalReflection.drive r s n i) = fun s =>
        OpticalReflection.wave r s (n+2) i -
        (2*OpticalReflection.wave r s (n+1) i - OpticalReflection.wave r s n i) := by
      funext s
      rw [OpticalReflection.evolveStep]
      ring
    rw [e]
    exact (OpticalReflection.regularWave r _ i).sub
      (((OpticalReflection.regularWave r _ i).const_mul _).sub (OpticalReflection.regularWave r _ i))
  have dd := d.hasDerivAt.fun_sub ((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const (phase r n i))
  simp only [Pi.add_apply,leftOver,driveSplit,OpticalReflection.sensitivity,dd.deriv]
  simp

def screenAt (x : Shot) (F : Modes.Field) (t : ℤ) :=
  Flyby.plane (OpticalReflection.screen x) t (offset x.b)
    (accumulated (OpticalReflection.wave x.j 0) (oddPart x.b F) x.N) /
      Carrier.net x.j 0 x.N t mass

def slopeOf {x : Shot} (u : Span x) (F : Modes.Field) :=
  (screenAt x F u.hi - screenAt x F u.lo) / Flyby.separation u.lo u.hi

def readout (a : Sample) (F : Modes.Field) :=
  (a.x.b:ℝ) * (slopeOf a.incoming F - slopeOf a.outgoing F)

theorem screenSplit (x : Shot) (t : ℤ) :
    atPlane x t = screenAt x (phase x.j) t + screenAt x (leftOver x.j) t := by
  have e : twiceSummed (oddDrive x) =
      twiceSummed (oddPart x.b (phase x.j)) + twiceSummed (oddPart x.b (leftOver x.j)) := by
    funext n i
    simp only [oddDrive,actual,twiceSummed,oddPart,Pi.add_apply,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    ring
  unfold atPlane screenAt
  rw [← add_div,← transpose,← transpose,← transpose,e]
  exact congrArg (fun z => z / Carrier.net x.j 0 x.N t mass)
    (OpticalReflection.scanAdd _ _ _ _ _ _ _)

theorem lightSplit (a : Sample) :
    light a = readout a (phase a.x.j) + readout a (leftOver a.x.j) := by
  simp only [Accumulated.light,Accumulated.span,screenSplit,readout,slopeOf]
  ring

open LightDeflection.OpticalReflection (Estimate)
def budget (x : Shot) (F : Modes.Field) := forceCost (oddPart x.b F) x.N

theorem screenEstimate (x : Shot) (F : Modes.Field) (t : ℤ) :
    Estimate (screenAt x F t) (planeCost x t (fieldBudget x)) (planeCost x t (budget x F)) := by
  rw [screenAt,div_eq_inv_mul]
  unfold planeCost
  apply Estimate.scale
  unfold Flyby.plane
  apply Estimate.total
  intro i _
  apply Estimate.total
  intro d _
  split
  · apply Estimate.scale
    unfold Accumulated.accumulated Accumulated.bondCost Accumulated.fieldBudget SharedShear.budget
    rw [← mul_div_assoc,← div_mul_eq_mul_div]
    exact ((actionBound _ _ _ i (nb i d)).diff (actionBound _ _ _ (nb i d) i)).scale _
  · exact Estimate.empty

theorem spanEstimate {x : Shot} (u : Span x) (F : Modes.Field) :
    Estimate (slopeOf u F) (spanCost u (fieldBudget x)) (spanCost u (budget x F)) := by
  rw [slopeOf,div_eq_inv_mul]
  exact ((screenEstimate x F u.hi).diff (screenEstimate x F u.lo)).scale _

def lightError (a : Sample) :=
  Real.sqrt (totalCost a (fieldBudget a.x) * totalCost a (budget a.x (leftOver a.x.j)))

theorem lightBound (a : Sample) :
    |readout a (leftOver a.x.j)| ≤ lightError a := by
  have e := (((spanEstimate a.incoming (leftOver a.x.j)).diff
    (spanEstimate a.outgoing (leftOver a.x.j))).scale (a.x.b:ℝ)).product
  exact (Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt e)

def shearAt (A : Patch) (w : History) (t : ℕ) :=
  (t:ℝ) * currentProjection (MixedOnset.packet A w 0 t) (reach A t)

def ends (a : Sample) (f : ℕ → ℝ) :=
  (f (a.p.start+a.p.count+1) - f (a.p.start+1)) / a.p.count

def bodyPhase (a : Sample) (n : ℕ) (A : Patch) (w : History) :=
  Accumulated.scale a n A w * ends a (shearAt A w)

def bodyRest (a : Sample) (n : ℕ) (A : Patch) (w : History) :=
  Accumulated.scale a n A w * ends a (ChargeReversal.remainder A w)

theorem bodySplit (a : Sample) (n : ℕ) (A : Patch) (w : History) :
    pull a n A w = bodyPhase a n A w + bodyRest a n A w := by
  simp only [pull,mainTerm,adjustment,bodyPhase,bodyRest,ends,shearAt,projected,
    ChargeReversal.correction]
  push_cast
  have h : (a.p.count:ℝ) ≠ 0 := by exact_mod_cast a.p.duration.ne'
  field_simp
  ring

def controlGap (a : Sample) (n : ℕ) (A : Patch) (w : History) :=
  readout a (phase a.x.j) - bodyPhase a n A w

theorem splitGap (a : Sample) (n : ℕ) (A : Patch) (w : History) :
    light a - pull a n A w = controlGap a n A w +
      (readout a (leftOver a.x.j) - bodyRest a n A w) := by
  rw [lightSplit,bodySplit,controlGap]
  ring

abbrev Area := CubicSite → C3
def control (A : Patch) (w : History) (t : ℕ) : Area :=
  W (MixedOnset.packet A w 0 t)

def residualArea (A : Patch) (w : History) (t : ℕ) (c : ℝ) : Area :=
  fun i k => ChargeTurn.rateAt A w t i k -
    Complex.I * ((↑((t:ℝ) * ChargeReversal.spin i + c)):ℂ) * control A w t i k

/-- Independent common phases may be discarded at the two endpoints. -/
theorem gauge (A : Patch) (w : History) (t : ℕ) (c : ℝ) :
    ChargeReversal.remainder A w t = ChargeReversal.projected A w t
      (fun i => (t:ℝ) * ChargeReversal.spin i + c) := by
  have b := ChargeReversal.split A w t (fun i => (t:ℝ) * ChargeReversal.spin i + c)
  have a := ChargeReversal.split A w t (fun i => (t:ℝ) * ChargeReversal.spin i)
  simp only [ChargeReversal.shear,add_sub_add_right_eq_sub] at a b
  exact add_right_cancel (a.symm.trans b)

def areaCost (D : Patch) (f : Area) :=
  ∑ i ∈ D, ∑ d : C19Neighbor,
    |(Matter.inwardChart (nb i d) - Matter.inwardChart i) * c19Weight d| *
      (|-(1/361:ℝ)| * ∑ k, (Complex.normSq (f i k) + Complex.normSq (f (nb i d) k)))

theorem pairEstimate (x y u v : ℂ) :
    Estimate (star u * y + star x * v).im
      (Complex.normSq x + Complex.normSq y) (Complex.normSq u + Complex.normSq v) := by
  have e := (Estimate.diagonal (Complex.I*x) v).combine (Estimate.diagonal y (Complex.I*u))
  rw [add_comm (Complex.normSq u)]
  convert e using 1 <;> simp [dotR,Complex.mul_im,Complex.mul_re]
  ring

theorem endpointBound (A : Patch) (w : History) (t : ℕ) (c : ℝ) :
    Estimate (ChargeReversal.remainder A w t)
      (areaCost (reach A t) (control A w t)) (areaCost (reach A t) (residualArea A w t c)) := by
  rw [gauge A w t c]
  unfold ChargeReversal.projected areaCost
  dsimp only
  apply Estimate.total
  intro i _
  apply Estimate.total
  intro d _
  apply Estimate.scale
  apply Estimate.scale
  apply Estimate.total
  intro k _
  exact pairEstimate _ _ _ _

def endCost (a : Sample) (n : ℕ) (A : Patch) (w : History) (f : ℕ → Area) :=
  |Accumulated.scale a n A w / a.p.count| *
    (areaCost (reach A (a.p.start+a.p.count+1)) (f (a.p.start+a.p.count+1)) +
     areaCost (reach A (a.p.start+1)) (f (a.p.start+1)))

def bodyError (a : Sample) (n : ℕ) (A : Patch) (w : History) (c : ℕ → ℝ) :=
  Real.sqrt (endCost a n A w (control A w) *
    endCost a n A w (fun t => residualArea A w t (c t)))

theorem bodyBound (a : Sample) (n : ℕ) (A : Patch) (w : History) (c : ℕ → ℝ) :
    |bodyRest a n A w| ≤ bodyError a n A w c := by
  unfold bodyRest ends
  rw [← mul_div_assoc,← div_mul_eq_mul_div]
  have e := (((endpointBound A w (a.p.start+a.p.count+1) (c (a.p.start+a.p.count+1))).diff
    (endpointBound A w (a.p.start+1) (c (a.p.start+1)))).scale
      (Accumulated.scale a n A w / a.p.count)).product
  exact (Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt e)

/-- The unweighted local phase projections cancel against the reverse
bond. The oriented current multiplies each by a second odd factor. -/
def localPart (x : Q) (i j : CubicSite) :=
  -(∑ k, dotR (Complex.I * x.chi i k) (twist x i j k))

theorem reversed (x : Q) (i j : CubicSite) :
    localPart x i j + localPart x j i = 0 := by
  unfold localPart
  rw [contraction,contraction,← mul_add,← Finset.sum_add_distrib]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro k _
  simp [Complex.mul_re]
  ring

theorem directed (x : Q) (i j : CubicSite) :
    (Matter.inwardChart j - Matter.inwardChart i) * localPart x i j +
    (Matter.inwardChart i - Matter.inwardChart j) * localPart x j i =
    2 * (Matter.inwardChart j - Matter.inwardChart i) * localPart x i j := by
  linear_combination (Matter.inwardChart i - Matter.inwardChart j) * reversed x i j

variable (a : Sample) (n : ℕ) (A : Patch) (w : History) (c : ℕ → ℝ)

def error := lightError a + bodyError a n A w c

theorem margin :
    |Accumulated.light a - pull a n A w - controlGap a n A w| ≤ error a n A w c := by
  rw [splitGap,add_sub_cancel_left]
  exact (abs_sub _ _).trans (add_le_add (lightBound a) (bodyBound a n A w c))

theorem physicalMargin (h : Ranging.Aligned a n) (u : ChargeReversal.Uses a.p A w) (ω : ℝ) :
    |Release.conversion n * (optical a ω - 4 * material a) -
      (1 / Real.sqrt 2) * controlGap a n A w| ≤ (1 / Real.sqrt 2) * error a n A w c := by
  rw [direct a h u,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 1 / Real.sqrt 2)]
  exact mul_le_mul_of_nonneg_left (margin a n A w c) (by positivity)

variable {ι : Type} {l : Filter ι} {p : ι → Sample} {mesh : ι → ℕ}
    {patch : ι → Patch} {state : ι → History} (gaugeAt : ι → ℕ → ℝ)
    (align : ∀ᶠ i in l, Ranging.Aligned (p i) (mesh i))
    (uses : ∀ᶠ i in l, ChargeReversal.Uses (p i).p (patch i) (state i))

/-- Independent calibration from the two unperturbed matter snapshots
if the endpoint error vanishes after the physical weighting. -/
theorem fromMatter {P : ℝ}
    (base : Tendsto (fun i => bodyPhase (p i) (mesh i) (patch i) (state i)) l (𝓝 P))
    (small : Tendsto (fun i => bodyError (p i) (mesh i) (patch i) (state i) (gaugeAt i)) l (𝓝 0)) :
    Tendsto (fun i => pull (p i) (mesh i) (patch i) (state i)) l (𝓝 P) := by
  have h : Tendsto (fun i => bodyRest (p i) (mesh i) (patch i) (state i)) l (𝓝 0) := by
    apply squeeze_zero_norm' _ small
    filter_upwards with i
    rw [Real.norm_eq_abs]
    exact bodyBound _ _ _ _ _
  simpa only [bodySplit,add_zero] using base.add h

include align uses in
theorem compare {P : ℝ} (pos : 0 < P) (ω : ι → ℝ)
    (hp : Tendsto (fun i => pull (p i) (mesh i) (patch i) (state i)) l (𝓝 P))
    (small : Tendsto (fun i => error (p i) (mesh i) (patch i) (state i) (gaugeAt i)) l (𝓝 0)) :
    Tendsto (fun i => optical (p i) (ω i) / material (p i)) l (𝓝 4) ↔
    Tendsto (fun i => controlGap (p i) (mesh i) (patch i) (state i)) l (𝓝 0) := by
  rw [decision align uses pos ω hp]
  have e : Tendsto (fun i => Accumulated.light (p i) -
      pull (p i) (mesh i) (patch i) (state i) -
      controlGap (p i) (mesh i) (patch i) (state i)) l (𝓝 0) := by
    apply squeeze_zero_norm' _ small
    filter_upwards with i
    rw [Real.norm_eq_abs]
    exact margin _ _ _ _ _
  constructor
  · intro h
    simpa only [sub_zero,sub_sub_cancel] using h.sub e
  · intro h
    simpa only [add_zero,sub_add_cancel] using e.add h

include align uses in
theorem exclude {P ε : ℝ} (pos : 0 < P) (ω : ι → ℝ)
    (hp : Tendsto (fun i => pull (p i) (mesh i) (patch i) (state i)) l (𝓝 P))
    (positive : 0 < ε)
    (separated : ∃ᶠ i in l, error (p i) (mesh i) (patch i) (state i) (gaugeAt i) + ε ≤
      |controlGap (p i) (mesh i) (patch i) (state i)|) :
    ¬ Tendsto (fun i => optical (p i) (ω i) / material (p i)) l (𝓝 4) := by
  intro target
  have t := ((decision align uses pos ω hp).mp target).abs
  rw [abs_zero] at t
  obtain ⟨i,far,near⟩ := (separated.and_eventually (t.eventually (gt_mem_nhds positive))).exists
  have b := margin (p i) (mesh i) (patch i) (state i) (gaugeAt i)
  have e := abs_sub_abs_le_abs_sub (controlGap (p i) (mesh i) (patch i) (state i))
    (Accumulated.light (p i) - pull (p i) (mesh i) (patch i) (state i))
  rw [abs_sub_comm] at b
  linarith only [e,b,far,near]

end LightDeflection.SharedShear
