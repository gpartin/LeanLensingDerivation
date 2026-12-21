import LightDeflection.SharedShear
import LightDeflection.Phase

noncomputable section
namespace LightDeflection.ClockBend
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.Joint LightDeflection.SharedShear
set_option maxHeartbeats 1600000

abbrev Profile := CubicSite → ℝ

def skew (b : ℤ) (p : Profile) : Profile := fun i => (p i - p (mirror b i)) / 2

/-- Linear response to a spatial phase rate, on the unmodified control. -/
def drive (r : Run) (p : Profile) : Modes.Field := fun n i =>
  let x := lit r 0 (n+1)
  ((n+1:ℕ):ℂ) * ((Wave.tick:ℂ)^2 * (2 * bonds i (fun j =>
    Complex.I * ((p j:ℂ) - p i) * SharedShear.coupling x i j 0)))

theorem native (r : Run) : drive r ChargeReversal.spin = SharedShear.phase r := rfl

theorem controlMirror (x : Shot) (n : ℕ) (i j : CubicSite) :
    SharedShear.coupling (lit x.j 0 n) (mirror x.b i) (mirror x.b j) 0 =
    SharedShear.coupling (lit x.j 0 n) i j 0 := by
  have e : lit x.j 0 n = viewed x.b (lit x.j 0 n) := by
    simpa only [lit,x.sym] using packetMirror x.j.a x.j.e x.j.A x.j.c
      (b:=x.b) (s:=0) (Or.inr rfl) n
  exact (congrArg (fun y => SharedShear.coupling y i j 0) e).symm

/-- Exact cancellation at the force level, before any absolute values.
Works for arbitrary source profiles on both sides of every screen. -/
theorem antisymmetric (x : Shot) (p : Profile) :
    oddPart x.b (drive x.j p) = drive x.j (skew x.b p) := by
  funext n i
  have mirrored (f : CubicSite → ℂ) :
      bonds (mirror x.b i) f = bonds i (fun j => f (mirror x.b j)) := by
    unfold bonds
    symm
    apply Fintype.sum_equiv flipDir
    intro d
    simp only [keepWeight,mirroredNeighbor]
  simp only [oddPart,drive]
  rw [mirrored]
  simp only [controlMirror]
  simp only [bonds,skew,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_ofNat,
    Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d _
  ring

def factor := Matter.H * Matter.g / Matter.S
theorem factorPos : 0 < factor := by
  have g : 0 < Matter.g := by norm_num [Matter.g,Stage2.slope,Stage2.w]
  have h := Matter.positiveS
  unfold factor Matter.H
  positivity

theorem spinLaw (i : CubicSite) : ChargeReversal.spin i = -factor * Matter.dclock i := by
  unfold ChargeReversal.spin factor
  ring

theorem nearSign {b : ℤ} (hb : 0 < b) (i : CubicSite) (hi : lateral i < b) :
    skew b ChargeReversal.spin i < 0 := by
  have d : Matter.dclock (mirror b i) < Matter.dclock i :=
    div_lt_div_of_pos_right (greenOrder hb i hi) (by norm_num)
  rw [skew,spinLaw,spinLaw]
  exact div_neg_of_neg_of_pos (sub_neg.mpr
    (mul_lt_mul_of_neg_left d (neg_neg_of_pos factorPos))) (by norm_num)

def shape : Profile := fun i => -(Real.sqrt 2 / latticeRadius i)
def scaleAt (m : ℕ) := (m:ℝ) * (m+1:ℝ) *
  (ChargeReversal.spin (Release.radial (m+1)) - ChargeReversal.spin (Release.radial m))
def fine (m : ℕ) : Profile := fun i => ChargeReversal.spin i - scaleAt m * shape i

theorem radialShape (m : ℕ) : shape (Release.radial m) = -(1 / (m:ℝ)) := by
  rw [shape,Release.radialSize]
  have z : Real.sqrt 2 ≠ 0 := by positivity
  by_cases h : (m:ℝ) = 0
  · simp [h]
  · field_simp

theorem exactLink {m : ℕ} (hm : 0 < m) :
    fine m (Release.radial (m+1)) = fine m (Release.radial m) := by
  simp only [fine,scaleAt,radialShape,Nat.cast_add,Nat.cast_one]
  have h : (0:ℝ) < m := by exact_mod_cast hm
  field_simp
  ring

def limitScale := factor * (mu / Real.sqrt 2)
theorem limitPos : 0 < limitScale :=
  mul_pos factorPos (div_pos mu_pos (by positivity))

/-- The detector is linear in the weak drive for the fixed control. -/
def mix (c : ℝ) (F G : Modes.Field) : Modes.Field :=
  fun k i => (c:ℂ) * F k i + G k i

theorem combineAction (f F G : Modes.Field) (c : ℝ) (b : ℤ) (N : ℕ) (i j : CubicSite) :
    Accumulated.action f (oddPart b (mix c F G)) N i j =
      c * Accumulated.action f (oddPart b F) N i j +
      Accumulated.action f (oddPart b G) N i j := by
  unfold Accumulated.action
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have h (z x y : ℂ) : dotR z ((c:ℂ)*x+y) = c * dotR z x + dotR z y := by
    simp [dotR,Complex.mul_re,Complex.mul_im]
    ring
  have t : oddPart b (mix c F G) k i =
      (c:ℂ) * oddPart b F k i + oddPart b G k i := by unfold oddPart mix; ring
  rw [t,h]

theorem combineScreen (x : Shot) (c : ℝ) (F G : Modes.Field) (t : ℤ) :
    screenAt x (mix c F G) t = c * screenAt x F t + screenAt x G t := by
  unfold screenAt
  rw [← mul_div_assoc,← add_div]
  congr 1
  unfold Flyby.plane
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  split
  · simp only [Accumulated.accumulated,combineAction]
    ring
  · ring

theorem combine (a : Sample) (c : ℝ) (F G : Modes.Field) :
    readout a (mix c F G) = c * readout a F + readout a G := by
  simp only [readout,slopeOf,combineScreen]
  ring

theorem separate (r : Run) (m : ℕ) :
    SharedShear.phase r = mix (scaleAt m) (drive r shape) (drive r (fine m)) := by
  rw [← native]
  funext n i
  simp only [drive,mix,bonds,fine,Complex.ofReal_sub,Complex.ofReal_mul,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  ring

def response (a : Sample) := readout a (drive a.x.j shape)
def rest (r : Run) (m : ℕ) := drive r (fine m) + leftOver r

theorem full (a : Sample) (m : ℕ) :
    Accumulated.light a = scaleAt m * response a + readout a (rest a.x.j m) := by
  rw [SharedShear.lightSplit,separate a.x.j m,combine,add_assoc]
  unfold response rest
  have e (F G : Modes.Field) : F + G = mix 1 F G := by funext n i; simp [mix]
  rw [e,combine,one_mul]

def error (a : Sample) (m : ℕ) :=
  Real.sqrt (Accumulated.totalCost a (Accumulated.fieldBudget a.x) *
    Accumulated.totalCost a (SharedShear.budget a.x (rest a.x.j m)))

theorem exactBound (a : Sample) (m : ℕ) :
    |Accumulated.light a - scaleAt m * response a| ≤ ClockBend.error a m := by
  rw [full a m,add_sub_cancel_left]
  have e := (((spanEstimate a.incoming (rest a.x.j m)).diff
      (spanEstimate a.outgoing (rest a.x.j m))).scale (a.x.b:ℝ)).product
  exact (Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt e)

theorem inward (a : Sample) (m : ℕ)
    (h : ClockBend.error a m < scaleAt m * response a) :
    0 < Accumulated.light a := by
  linarith only [h,(abs_le.mp (exactBound a m)).1]

/-- A symmetric phase profile is invisible on the actual normalized cuts. -/
theorem skewRead (a : Sample) (p : Profile) :
    readout a (drive a.x.j p) = readout a (drive a.x.j (skew a.x.b p)) := by
  have h : skew a.x.b (skew a.x.b p) = skew a.x.b p := by
    funext i
    simp only [skew,twice]
    ring
  simp only [readout,slopeOf,screenAt,antisymmetric,h]

private theorem radiusSq (i : CubicSite) :
    latticeRadius i ^ 2 = (i 0:ℝ)^2+(i 1:ℝ)^2+(i 2:ℝ)^2 := by
  unfold latticeRadius
  rw [PiLp.norm_eq_of_L2,Fin.sum_univ_three]
  simp only [Real.norm_eq_abs,sq_abs]
  simpa using Real.sq_sqrt (show 0 ≤ (i 0:ℝ)^2+(i 1:ℝ)^2+(i 2:ℝ)^2 by positivity)

/-- Off-axis contrast is a function of both radii. No differentiation
of the error in the far-field clock law is used. -/
theorem contrast (b : ℤ) (i : CubicSite)
    (hi : 0 < latticeRadius i) (hj : 0 < latticeRadius (mirror b i)) :
    skew b shape i =
      -Real.sqrt 2 * (b:ℝ) * ((b:ℝ) - lateral i) /
      (latticeRadius i * latticeRadius (mirror b i) *
        (latticeRadius i + latticeRadius (mirror b i))) := by
  have e : latticeRadius (mirror b i)^2 - latticeRadius i^2 =
      2 * (b:ℝ) * ((b:ℝ) - lateral i) := by
    rw [radiusSq,radiusSq]
    simp [mirror,lateral]
    ring
  unfold skew shape
  field_simp
  linear_combination -e

/-- Exact diagonal strip through the lattice parallel to the incident
direction, not a postulate that the pulse follows this strip. -/
def point (m z : ℤ) : CubicSite := ![0,z+m,z-m]

theorem stripShape (m z : ℤ) :
    shape (point m z) = -(1 / LightDeflection.dist m z) := by
  have e : latticeRadius (point m z) = Real.sqrt 2 * LightDeflection.dist m z := by
    rw [← Real.sqrt_sq (lattice_radius_nonnegative _),radiusSq]
    simp [point,LightDeflection.dist]
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    ring
  rw [shape,e]
  by_cases h : LightDeflection.dist m z = 0
  · simp [h]
  · field_simp

/-- Antiderivative of the inverse-radius reference shape along the strip. -/
def path (m L : ℝ) := LightDeflection.correction (-1) 1 m L

theorem pathRate (m L z : ℤ) (hm : 0 < m) :
    HasDerivAt (path m L) (shape (point m z)) (z:ℝ) := by
  simpa [path,stripShape,neg_div] using (LightDeflection.gradient (-1) 1 L z
    (show (0:ℝ)<m by exact_mod_cast hm)).1

theorem pathTurn {m : ℝ} (hm : 0 < m) (L : ℝ) :
    HasDerivAt (fun b => path b L L)
      (2/m * (L/LightDeflection.dist m L)) m := by
  have h := (LightDeflection.gradient (-1) 1 L L hm).2
  rw [LeanMetric.Rays.exitHeading] at h
  simpa [path,LightDeflection.dist,neg_div] using h

theorem fullPath {m : ℝ} (hm : 0 < m) :
    Tendsto (fun L => m * deriv (fun b => path b L L) m) atTop (𝓝 2) := by
  have t := (LightDeflection.distant (-1) 1 m).const_mul m
  rw [show m * (-(2 * (-1) * 1 / m)) = 2 by field_simp] at t
  apply t.congr
  intro L
  rw [(LightDeflection.angleRate _ _ _ _).deriv]
  exact congrArg (m * ·) (LightDeflection.gradient (-1) 1 L L hm).2.deriv.symm

/-- At all large distances the phase *value* error decays faster than
inverse radius. No off-axis bound on the differenced error is inferred. -/
theorem farError :
    Tendsto (fun i => latticeRadius i * (ChargeReversal.spin i - limitScale * shape i))
      cofinite (𝓝 0) := by
  have h := Matter.farCalibration (-factor)
  have e : -factor * mu + limitScale * Real.sqrt 2 = 0 := by
    unfold limitScale
    field_simp
    ring
  have v := h.add_const (limitScale * Real.sqrt 2)
  rw [e] at v
  apply v.congr'
  have nonzero := mul_ne_zero (neg_ne_zero.mpr factorPos.ne') mu_pos.ne'
  filter_upwards [h.eventually_ne nonzero] with i hi
  have nz := (mul_ne_zero_iff.mp hi).1
  rw [spinLaw,shape,Matter.potential]
  field_simp
  ring

variable {ι : Type} {l : Filter ι} {p : ι → Sample} {mesh index : ι → ℕ}

/-- Keep native units until after the signed four-cut sum. -/
theorem physical (a : Sample) {n : ℕ} (h : Ranging.Aligned a n) (ω : ℝ) (m : ℕ) :
    Release.conversion n * optical a ω =
      (1 / Real.sqrt 2) * (scaleAt m * response a + readout a (rest a.x.j m)) := by
  rw [Accumulated.lightLaw a h,← mul_assoc,Passage.units _ h,full a m]

theorem transfer (scale : Tendsto scaleAt atTop (𝓝 limitScale))
    (ha : ∀ᶠ i in l, Ranging.Aligned (p i) (mesh i)) (ω : ι → ℝ)
    (far : Tendsto index l atTop) {B D : ℝ}
    (signal : Tendsto (fun i => response (p i)) l (𝓝 B))
    (other : Tendsto (fun i => readout (p i) (rest (p i).x.j (index i))) l (𝓝 D)) :
    Tendsto (fun i => Release.conversion (mesh i) * optical (p i) (ω i)) l
      (𝓝 ((1 / Real.sqrt 2) * (limitScale * B + D))) := by
  apply ((((scale.comp far).mul signal).add other).const_mul (1 / Real.sqrt 2)).congr'
  filter_upwards [ha] with i h
  exact (physical _ h _ _).symm

theorem negligible
    (small : Tendsto (fun i => ClockBend.error (p i) (index i)) l (𝓝 0)) :
    Tendsto (fun i => readout (p i) (rest (p i).x.j (index i))) l (𝓝 0) := by
  apply squeeze_zero_norm' _ small
  filter_upwards with i
  have b := exactBound (p i) (index i)
  rw [full (p i) (index i),add_sub_cancel_left] at b
  rwa [Real.norm_eq_abs]

theorem swap (m z : ℤ) :
    mirror (2*m+1) (point m z) = point (m+1) z := by
  funext k
  fin_cases k <;> simp [mirror,point] <;> ring

/-- Unlike the inverse-radius template, this sign is for the native
C19 point family at every longitudinal offset, including both wings. -/
theorem stripSign {m : ℤ} (hm : 0 < m) (z : ℤ) :
    ChargeReversal.spin (point m z) < ChargeReversal.spin (point (m+1) z) := by
  have h := nearSign (b:=2*m+1) (by omega) (point m z) (by simp [point,lateral]; omega)
  rw [skew,swap] at h
  linarith

theorem scalePos {m : ℕ} (hm : 0 < m) : 0 < scaleAt m := by
  have e (n : ℕ) : point n 0 = Release.radial n := by simp [point,Release.radial]
  have h := stripSign (show (0:ℤ) < m by exact_mod_cast hm) 0
  rw [← Nat.cast_add_one,e,e] at h
  exact mul_pos (by positivity) (sub_pos.mpr h)

theorem midpoint {m : ℕ} (hm : 0 < m) :
    skew (2*(m:ℤ)+1) (fine m) (Release.radial m) = 0 := by
  have e (n : ℕ) : point n 0 = Release.radial n := by simp [point,Release.radial]
  rw [skew,← e m,swap,← Nat.cast_add_one,e,e,exactLink hm,sub_self,zero_div]

end LightDeflection.ClockBend
