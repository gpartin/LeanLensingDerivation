import LightDeflection.OpticalReflection
import LightDeflection.ChargeReversal

noncomputable section
namespace LightDeflection.Accumulated
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.Joint
set_option maxHeartbeats 1200000

/-- x and y are source-free transverse amplitudes at two ends of a bond.
p is the first sum of the actual weak force increments at the first end. -/
abbrev Trace := ℕ → ℂ
def impulse (F : Trace) (n : ℕ) := ∑ k ∈ Finset.range n, F k
def travel (F : Trace) (n : ℕ) := ∑ k ∈ Finset.range (n-1), impulse F (k+1)
def side (f : Trace) (n : ℕ) := f n + f (n+1)
def together (x y : Trace) (n : ℕ) := x n + y n
def terminal (x y : Trace) (N : ℕ) := together x y N + together x y (N+1)
def timePrefix (x y : Trace) (N n : ℕ) :=
  ∑ k ∈ Finset.range n, (side y k + side y (k+1) - terminal x y N)
def anchor (x y : Trace) (N n : ℕ) :=
  together x y (N+1) + timePrefix x y N n - timePrefix x y N N
def weight (x y : Trace) (N k : ℕ) := side y (k+1) - anchor x y N (k+1)

theorem impulseStep (F : Trace) (n : ℕ) :
    impulse F (n+1) = impulse F n + F n := Finset.sum_range_succ F n

theorem travelStep (F : Trace) (n : ℕ) :
    travel F (n+1) = travel F n + impulse F n := by
  cases n with
  | zero => simp [travel,impulse]
  | succ n => simp [travel,Finset.sum_range_succ]

theorem anchorStep (x y : Trace) (N n : ℕ) :
    anchor x y N (n+1) = anchor x y N n +
      (side y n + side y (n+1) - terminal x y N) := by
  simp only [anchor,timePrefix,Finset.sum_range_succ]
  ring

/-- Only differences of neighboring time diagonals survive. This expression
keeps the actual last two layers, without a final-rest assumption. -/
theorem lastWeight (x y : Trace) (n : ℕ) :
    weight x y (n+1) n = y (n+1) - x (n+2) := by
  unfold weight anchor side together
  ring

def one (x y F : Trace) (n : ℕ) :=
  dotR (side y n) (impulse F n) -
    (dotR (together x y (n+1)) (travel F (n+1)) - dotR (together x y n) (travel F n))
def edge (x y F : Trace) (N n : ℕ) :=
  dotR (terminal x y N) (travel F n) + dotR (anchor x y N n) (impulse F n) -
  (dotR (together x y n) (travel F n) + dotR (together x y (n+1)) (travel F (n+1)))

private theorem dotAdd (a b c : ℂ) : dotR (a+b) c = dotR a c + dotR b c := by
  simp [dotR,add_mul]
private theorem dotAddR (a b c : ℂ) : dotR a (b+c) = dotR a b + dotR a c := by
  simp [dotR,mul_add]
private theorem dotSub (a b c : ℂ) : dotR (a-b) c = dotR a c - dotR b c := by
  simp [dotR,sub_mul]

theorem byParts (x y F : Trace) (N n : ℕ) :
    one x y F n + one x y F (n+1) =
      dotR (weight x y N n) (F n) + (edge x y F N (n+1) - edge x y F N n) := by
  unfold one weight edge
  rw [anchorStep,impulseStep,travelStep F n]
  simp only [dotAdd,dotAddR,dotSub]
  ring

theorem integrated (x y F : Trace) (N : ℕ) :
    ∑ n ∈ Finset.range N, (one x y F n + one x y F (n+1)) =
      ∑ n ∈ Finset.range N, dotR (weight x y N n) (F n) := by
  have a : edge x y F N 0 = 0 := by simp [edge,travel,impulse,dotR]
  have b : edge x y F N N = 0 := by
    unfold edge terminal
    rw [show anchor x y N N = together x y (N+1) by unfold anchor; ring,travelStep]
    simp only [dotAdd,dotAddR]
    ring
  simp_rw [byParts x y F N]
  rw [Finset.sum_add_distrib,Finset.sum_range_sub,b,a,sub_zero,add_zero]

def trace (f : Modes.Field) (i : CubicSite) : Trace := fun n => f n i

theorem oriented (f F : Modes.Field) (n : ℕ) (i j : CubicSite) :
    OpticalReflection.link f (twiceSummed F) n i j =
    (one (trace f i) (trace f j) (trace F i) n -
      one (trace f j) (trace f i) (trace F j) n)/2 := by
  have e (k : ℕ) (l : CubicSite) : twiceSummed F k l = travel (trace F l) k := rfl
  simp only [OpticalReflection.link,e,one,side,together,travelStep]
  simp only [trace,dotR,Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.add_re,
    Complex.add_im,Complex.star_def,Complex.conj_re,Complex.conj_im]
  ring

def action (f F : Modes.Field) (N : ℕ) (i j : CubicSite) :=
  ∑ k ∈ Finset.range N, dotR (weight (trace f i) (trace f j) N k) (F k i)

def accumulated (f F : Modes.Field) (N : ℕ) : Flyby.Bond := fun i d =>
  c19Weight d * ((action f F N i (nb i d) - action f F N (nb i d) i)/2)

theorem transpose (f F : Modes.Field) (N : ℕ) :
    OpticalReflection.transfer f (twiceSummed F) N = accumulated f F N := by
  funext i d
  unfold OpticalReflection.transfer accumulated
  rw [← Finset.mul_sum]
  congr 1
  let a := one (trace f i) (trace f (nb i d)) (trace F i)
  let b := one (trace f (nb i d)) (trace f i) (trace F (nb i d))
  have t (n : ℕ) :
      OpticalReflection.link f (twiceSummed F) n i (nb i d) +
        OpticalReflection.link f (twiceSummed F) (n+1) i (nb i d) =
      ((a n + a (n+1)) - (b n + b (n+1)))/2 := by
    rw [oriented,oriented]
    unfold a b
    ring
  simp_rw [t]
  rw [← Finset.sum_div,Finset.sum_sub_distrib]
  unfold a b
  rw [integrated,integrated]
  rfl


/-- A change in the kick time sees only the adjacent control amplitudes
relative to the terminal pair. No evolving perturbed displacement occurs. -/
theorem weightStep (x y : Trace) (N k : ℕ) :
    weight x y N k - weight x y N (k+1) =
      2 * side y (k+1) - terminal x y N := by
  unfold weight
  rw [anchorStep x y N (k+1)]
  ring

/-- Equal and opposite perturbations at neighboring force times. -/
theorem doublet (x y : Trace) (N k : ℕ) (z : ℂ) :
    dotR (weight x y N k) z + dotR (weight x y N (k+1)) (-z) =
      dotR (2 * side y (k+1) - terminal x y N) z := by
  rw [← weightStep x y N k,dotSub]
  simp [dotR,sub_eq_add_neg]

def oddDrive (x : Shot) : Modes.Field :=
  oddPart x.b (OpticalReflection.sensitivity x.j)

def atPlane (x : Shot) (t : ℤ) :=
  Flyby.plane (OpticalReflection.screen x) t (offset x.b)
    (accumulated (OpticalReflection.wave x.j 0) (oddDrive x) x.N) /
      Carrier.net x.j 0 x.N t mass

theorem measure (x : Shot) (ω : ℝ) (t : ℤ) : planeRate x ω t = atPlane x t := by
  rw [Passage.exactReading,OpticalReflection.readEq]
  unfold OpticalReflection.read OpticalReflection.scan OpticalReflection.asymmetric atPlane oddDrive
  rw [transpose]

def span {x : Shot} (u : Span x) :=
  (atPlane x u.hi - atPlane x u.lo) / Flyby.separation u.lo u.hi
def light (a : Sample) := (a.x.b:ℝ) * (span a.incoming - span a.outgoing)

theorem lightLaw (a : Sample) {n : ℕ} (h : Ranging.Aligned a n) (ω : ℝ) :
    optical a ω = Ranging.unitLength n * light a := by
  simp only [optical,h.impact,lightRate,slopeAt,measure,light,span,mul_assoc]

/-- Calibration, in the full coordinate chart, for the same mixed launch.
The prefactor contains the observed clock lag. The optical experiment
has no role in choosing the amplitude, charge or temporal phase. -/
def scale (a : Sample) (n : ℕ) (A : Patch) (w : History) :=
  38 * Ranging.baseline a.p ^ 2 * (Receiver.legTime 76 n / Ranging.rate)^2 /
    MixedOnset.initial A w
def mainTerm (a : Sample) (n : ℕ) (A : Patch) (w : History) :=
  scale a n A w * ChargeReversal.shear A w (a.p.start+a.p.count+1) ChargeReversal.spin
def adjustment (a : Sample) (n : ℕ) (A : Patch) (w : History) :=
  scale a n A w * ChargeReversal.correction A w a.p.start a.p.count
def pull (a : Sample) (n : ℕ) (A : Patch) (w : History) :=
  mainTerm a n A w + adjustment a n A w

variable {n : ℕ} {A : Patch} {w : History}

theorem matterLaw (a : Sample) (h : Ranging.Aligned a n) (u : ChargeReversal.Uses a.p A w) :
    material a = Ranging.unitLength n * pull a n A w / 4 := by
  have t := ChargeReversal.aligned a u 1 n h
  rw [one_mul] at t
  rw [t]
  unfold pull mainTerm adjustment scale
  ring

def residual (a : Sample) (n : ℕ) (A : Patch) (w : History) (c g : ℝ) :=
  g * Ranging.unitLength n * (light a - (c/4) * pull a n A w)

theorem comparison (a : Sample) (h : Ranging.Aligned a n) (u : ChargeReversal.Uses a.p A w)
    (c g ω : ℝ) :
    g * (optical a ω - c * material a) = residual a n A w c g := by
  rw [lightLaw a h,matterLaw a h u]
  unfold residual
  ring

theorem physical (a : Sample) (h : Ranging.Aligned a n) (u : ChargeReversal.Uses a.p A w)
    (c g : ℝ) :
    Tendsto (combinedSlope a n c g) (𝓝[≠] 0) (𝓝 (residual a n A w c g)) := by
  rw [← comparison a h u c g 0]
  exact nativeCombined a n h c g 0

/-- The native conversion cancels the mesh-dependent ruler length,
without canceling the measured lag in the material scale. -/
theorem direct (a : Sample) (h : Ranging.Aligned a n) (u : ChargeReversal.Uses a.p A w)
    (ω : ℝ) :
    Release.conversion n * (optical a ω - 4 * material a) =
      (1 / Real.sqrt 2) * (light a - pull a n A w) := by
  rw [comparison a h u,residual,Passage.units a h]
  norm_num


/- Force budget in the single-sum representation. The two costs depend
respectively on the unperturbed signal and the actual odd force variation. -/
open LightDeflection.OpticalReflection (Estimate)
def kernelCost (f : Modes.Field) (N : ℕ) (i j : CubicSite) :=
  ∑ k ∈ Finset.range N, Complex.normSq (weight (trace f i) (trace f j) N k)
def forceCost (F : Modes.Field) (N : ℕ) (i _j : CubicSite) :=
  ∑ k ∈ Finset.range N, Complex.normSq (F k i)

theorem actionBound (f F : Modes.Field) (N : ℕ) (i j : CubicSite) :
    Estimate (action f F N i j) (kernelCost f N i j) (forceCost F N i j) := by
  unfold action kernelCost forceCost
  exact Estimate.total fun _ _ => Estimate.diagonal _ _

abbrev Cost := CubicSite → CubicSite → ℝ
def bondCost (c : Cost) : Flyby.Bond := fun i d =>
  |c19Weight d / 2| * (c i (nb i d) + c (nb i d) i)
def planeCost (x : Shot) (t : ℤ) (c : Cost) :=
  |(Carrier.net x.j 0 x.N t mass)⁻¹| *
    Flyby.plane (OpticalReflection.screen x) t (fun i d => |offset x.b i d|) (bondCost c)
def fieldBudget (x : Shot) := kernelCost (OpticalReflection.wave x.j 0) x.N
def driveBudget (x : Shot) := forceCost (oddDrive x) x.N

theorem planeBound (x : Shot) (t : ℤ) :
    Estimate (atPlane x t) (planeCost x t (fieldBudget x)) (planeCost x t (driveBudget x)) := by
  rw [atPlane,div_eq_inv_mul]
  unfold planeCost
  apply Estimate.scale
  unfold Flyby.plane
  apply Estimate.total
  intro i _
  apply Estimate.total
  intro d _
  split
  · apply Estimate.scale
    unfold accumulated bondCost fieldBudget driveBudget
    rw [← mul_div_assoc,← div_mul_eq_mul_div]
    exact ((actionBound _ _ _ i (nb i d)).diff (actionBound _ _ _ (nb i d) i)).scale _
  · exact Estimate.empty

def spanCost {x : Shot} (u : Span x) (c : Cost) :=
  |(Flyby.separation u.lo u.hi)⁻¹| * (planeCost x u.hi c + planeCost x u.lo c)
theorem spanBound {x : Shot} (u : Span x) :
    Estimate (span u) (spanCost u (fieldBudget x)) (spanCost u (driveBudget x)) := by
  rw [span,div_eq_inv_mul]
  exact ((planeBound x u.hi).diff (planeBound x u.lo)).scale _

def totalCost (a : Sample) (c : Cost) :=
  |(a.x.b:ℝ)| * (spanCost a.incoming c + spanCost a.outgoing c)
def capacity (a : Sample) := totalCost a (fieldBudget a.x) * totalCost a (driveBudget a.x)

theorem ceiling (a : Sample) : light a ^ 2 ≤ capacity a :=
  (((spanBound a.incoming).diff (spanBound a.outgoing)).scale (a.x.b:ℝ)).product

/-- Use the native unit conversion on both terms. No adjustable scale or
choice of reference frequency enters the resulting ratio. -/
theorem quotient (a : Sample) (h : Ranging.Aligned a n) (u : ChargeReversal.Uses a.p A w)
    (ω : ℝ) : optical a ω / material a = 4 * light a / pull a n A w := by
  rw [lightLaw a h,matterLaw a h u,div_div_eq_mul_div]
  have nz := (Ranging.rangePositive h.refined h.timePos).ne'
  rw [mul_assoc,mul_div_mul_left _ _ nz,mul_comm]

variable {ι : Type} {l : Filter ι} {p : ι → Sample} {mesh : ι → ℕ}
    {patch : ι → Patch} {state : ι → History}
    (align : ∀ᶠ i in l, Ranging.Aligned (p i) (mesh i))
    (uses : ∀ᶠ i in l, ChargeReversal.Uses (p i).p (patch i) (state i))

include align uses in
theorem calibrated {P : ℝ}
    (hp : Tendsto (fun i => pull (p i) (mesh i) (patch i) (state i)) l (𝓝 P)) :
    Tendsto (fun i => Release.conversion (mesh i) * material (p i)) l
      (𝓝 ((1 / Real.sqrt 2) * P / 4)) := by
  apply ((hp.const_mul (1 / Real.sqrt 2)).div_const 4).congr'
  filter_upwards [align,uses] with i a u
  rw [matterLaw _ a u,← mul_div_assoc,← mul_assoc,Passage.units _ a]

include align uses in
theorem decision {P : ℝ} (pos : 0 < P) (ω : ι → ℝ)
    (hp : Tendsto (fun i => pull (p i) (mesh i) (patch i) (state i)) l (𝓝 P)) :
    Tendsto (fun i => optical (p i) (ω i) / material (p i)) l (𝓝 4) ↔
    Tendsto (fun i => light (p i) - pull (p i) (mesh i) (patch i) (state i)) l (𝓝 0) := by
  constructor
  · intro h
    have d := ((h.mul hp).div_const 4).sub hp
    rw [show 4 * P / 4 - P = 0 by ring] at d
    apply d.congr'
    filter_upwards [align,uses,hp.eventually_ne pos.ne'] with i a u nz
    rw [quotient _ a u,div_mul_cancel₀ _ nz]
    ring
  · intro h
    have d := (((h.add hp).const_mul 4).div hp pos.ne')
    rw [zero_add,mul_div_cancel_right₀ _ pos.ne'] at d
    apply d.congr'
    filter_upwards [align,uses] with i a u
    simp only [Pi.div_apply, quotient _ a u, sub_add_cancel]

include align uses in
theorem excludes {P ε : ℝ} (pos : 0 < P) (ω : ι → ℝ)
    (hp : Tendsto (fun i => pull (p i) (mesh i) (patch i) (state i)) l (𝓝 P))
    (gap : 0 < ε)
    (low : ∃ᶠ i in l, capacity (p i) ≤ (pull (p i) (mesh i) (patch i) (state i))^2 - ε) :
    ¬ Tendsto (fun i => optical (p i) (ω i) / material (p i)) l (𝓝 4) := by
  intro h
  have t := ((decision align uses pos ω hp).mp h).add hp
  rw [zero_add] at t
  simp only [sub_add_cancel] at t
  have z := (hp.pow 2).sub (t.pow 2)
  rw [sub_self] at z
  obtain ⟨i,hi,small⟩ := (low.and_eventually (z.eventually (gt_mem_nhds gap))).exists
  linarith only [hi,small,ceiling (p i)]

end LightDeflection.Accumulated
