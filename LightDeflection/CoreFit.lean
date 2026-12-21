import LightDeflection.ChargeReversal

noncomputable section
namespace LightDeflection.CoreFit
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Matter
open LightDeflection.MetricTransfer LightDeflection.MixedOnset
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 850000

/-- One diagonal label inward, i.e. two units of the coordinate chart. -/
def e : CubicSite := ![0,-1,1]
def pad (D : Patch) :=
  D ∪ D.image (fun i => i + e) ∪ D.image (fun i => i + -e)
def axis (f : Shape) : Shape := fun i => (f (i-e) - f (i+e))/2
def pair (D : Patch) (f x : Shape) := ∑ i ∈ D, f i * x i
def fit (D : Patch) (f x : Shape) := pair D (axis f) x / pair D (axis f) (axis f)
def rest (f x : Shape) (v : ℝ) : Shape := fun i => x i - v * axis f i
def cost (D : Patch) (f x : Shape) (v : ℝ) := ∑ i ∈ D, (rest f x v i)^2

variable {D : Patch} {f x : Shape}

theorem orthogonal (h : 0 < pair D (axis f) (axis f)) (x : Shape) :
    pair D (axis f) (rest f x (fit D f x)) = 0 := by
  have a (i : CubicSite) : axis f i * rest f x (fit D f x) i =
      axis f i * x i - fit D f x * (axis f i * axis f i) := by unfold rest; ring
  unfold pair
  simp only [a,Finset.sum_sub_distrib,← Finset.mul_sum]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ h.ne').symm

theorem uniqueFit (h : 0 < pair D (axis f) (axis f)) (x : Shape)
    (v : ℝ) (hv : v ≠ fit D f x) :
    cost D f x (fit D f x) < cost D f x v := by
  let u := fit D f x
  have a (i : CubicSite) : rest f x v i ^ 2 =
      rest f x u i ^ 2 + (v-u)^2 * (axis f i * axis f i) -
        (2*(v-u)) * (axis f i * rest f x u i) := by unfold rest; ring
  have pos : 0 < (v-u)^2 * pair D (axis f) (axis f) :=
    mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hv)) h
  have z := orthogonal h x
  unfold cost
  simp only [a,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  unfold pair at z pos
  unfold u at *
  rw [z,mul_zero,sub_zero]
  exact lt_add_of_pos_right _ pos

theorem shifted (zero : ∀ i ∉ D, f i = 0) (u : Shape) (d : CubicSite)
    (cover : D.image (fun i => i+d) ⊆ pad D) :
    (∑ i ∈ pad D, u i * f (i-d)) = ∑ i ∈ D, u (i+d) * f i := by
  rw [← Finset.sum_subset cover (f:=fun i => u i * f (i-d)) (by
    intro i _ hi
    have off : i-d ∉ D := by
      intro h
      exact hi (Finset.mem_image.mpr ⟨i-d,h,sub_add_cancel _ _⟩)
    rw [zero _ off,mul_zero])]
  rw [Finset.sum_image (by intro i _ j _ he; exact add_right_cancel he)]
  simp

theorem response (zero : ∀ i ∉ D, f i = 0) (u : Shape) :
    pair (pad D) u (axis f) = ∑ i ∈ D, ((u (i+e) - u (i + -e))/2)*f i := by
  have a := shifted zero u e (by
    intro i hi; exact Finset.mem_union_left _ (Finset.mem_union_right _ hi))
  have b := shifted zero u (-e) (by intro i hi; exact Finset.mem_union_right _ hi)
  simp only [sub_neg_eq_add] at b
  unfold pair axis
  simp only [← mul_div_assoc,mul_sub,← Finset.sum_div,Finset.sum_sub_distrib,a,b,
    div_mul_eq_mul_div,sub_mul]

def chart (b : ℤ) (i : CubicSite) := ((b:ℝ) - lateral i)/2

/-- No gain in mass. Exactly one unit of first moment per unit mass. -/
theorem calibrated (b : ℤ) (zero : ∀ i ∉ D, f i = 0) :
    pair (pad D) (fun _ => 1) (axis f) = 0 ∧
    pair (pad D) (chart b) (axis f) = ∑ i ∈ D, f i := by
  rw [response zero,response zero]
  constructor
  · simp
  apply Finset.sum_congr rfl
  intro i _
  have t : ((chart b) (i+e)-(chart b) (i + -e))/2 = 1 := by
    simp [chart,lateral,e]
    ring
  rw [t,one_mul]

/-- The ordinary first moment includes exactly the deformation moment. -/
theorem separate (b : ℤ) (zero : ∀ i ∉ D, f i = 0) (mass : 0 < ∑ i ∈ D, f i)
    (x : Shape) :
    pair (pad D) (chart b) x / (∑ i ∈ D, f i) =
      fit (pad D) f x + pair (pad D) (chart b) (rest f x (fit (pad D) f x)) /
        (∑ i ∈ D, f i) := by
  let v := fit (pad D) f x
  have eq : pair (pad D) (chart b) (rest f x v) =
      pair (pad D) (chart b) x - v * pair (pad D) (chart b) (axis f) := by
    unfold pair rest
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [eq,(calibrated b zero).2]
  unfold v
  field_simp
  ring

variable {A : Patch} {w : History}
def image (A : Patch) (w : History) (n : ℕ) (s : ℝ) :=
  CoreSplit.readAt A w n true s
def tangent (A : Patch) (w : History) (n : ℕ) : Shape :=
  fun i => deriv (fun s => image A w n s i) 0
def displacement (A : Patch) (w : History) (n : ℕ) (s : ℝ) :=
  fit (pad (reach A n)) (image A w n 0) (fun i => image A w n s i - image A w n 0 i)
def shiftSlope (A : Patch) (w : History) (n : ℕ) :=
  fit (pad (reach A n)) (image A w n 0) (tangent A w n)

theorem smooth (A : Patch) (w : History) (n : ℕ) :
    HasDerivAt (displacement A w n) (shiftSlope A w n) 0 := by
  unfold displacement shiftSlope fit pair tangent
  apply HasDerivAt.div_const
  apply HasDerivAt.fun_sum
  intro i _
  exact (((CoreSplit.regularAt A w n true i).hasDerivAt).sub_const _).const_mul _

theorem first (A : Patch) (w : History) : shiftSlope A w 0 = 0 := by
  have z : tangent A w 0 = fun _ => 0 := by
    funext i
    have same (s : ℝ) : image A w 0 s i = image A w 0 0 i := by
      by_cases h : i ∈ A
      · simp [image,CoreSplit.readAt,MixedOnset.packet,insertWave,mixed,retain,splice,evolve,h]
      · simp [image,CoreSplit.readAt,MixedOnset.packet,insertWave,splice,evolve,h,
          (gravityAxial s 1 i).2.2.1,(gravityAxial 0 1 i).2.2.1]
    unfold tangent
    rw [show (fun s => image A w 0 s i) = fun _ => image A w 0 0 i from funext same]
    simp
  simp [shiftSlope,z,fit,pair]


/-- This is the normalized intensity derivative, not the signed charge. -/
def intensity (b : ℤ) (A : Patch) (w : History) (n : ℕ) :=
  pair (pad (reach A n)) (chart b) (tangent A w n) / CoreSplit.mass A w n true 0

def deformation (b : ℤ) (A : Patch) (w : History) (n : ℕ) :=
  pair (pad (reach A n)) (chart b)
    (rest (image A w n 0) (tangent A w n) (shiftSlope A w n)) /
    CoreSplit.mass A w n true 0

theorem profileSplit (b : ℤ) (n : ℕ) (pos : 0 < CoreSplit.mass A w n true 0) :
    intensity b A w n = shiftSlope A w n + deformation b A w n := by
  have outside : ∀ i ∉ reach A n, image A w n 0 i = 0 :=
    fun _ hi => CoreSplit.outside true environment.self_of_nhds.1 hi
  exact separate b outside pos (tangent A w n)

theorem intensityDerivative (n : ℕ) (b : ℤ) (pos : 0 < CoreSplit.mass A w n true 0)
    (symm : CoreSplit.numerator A w n true b 0 = 0) :
    HasDerivAt (CoreSplit.location A w n true b) (intensity b A w n) 0 := by
  have d := CoreSplit.derivative true b pos symm
  have t (i : CubicSite) : HasDerivAt (fun s => image A w n s i) (tangent A w n i) 0 :=
    (CoreSplit.regularAt A w n true i).hasDerivAt
  have p : HasDerivAt (CoreSplit.numerator A w n true b)
      (∑ i ∈ reach A n, (((b:ℝ) - lateral i)/2)*tangent A w n i) 0 :=
    HasDerivAt.fun_sum (fun i _ => (t i).const_mul _)
  have padEq : pair (pad (reach A n)) (chart b) (tangent A w n) =
      ∑ i ∈ reach A n, (chart b) i * tangent A w n i := by
    symm
    apply Finset.sum_subset (by intro i hi; exact Finset.mem_union_left _ (Finset.mem_union_left _ hi))
    intro i _ hi
    have z : HasDerivAt (fun s => image A w n s i) 0 0 := by
      apply (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [environment] with s h
      exact CoreSplit.outside true h.1 hi
    rw [(t i).unique z,mul_zero]
  unfold intensity
  rw [padEq]
  rw [p.deriv] at d
  exact d

/-- Difference of the distances covered during two equal consecutive
windows. The sign is the sign of the difference of the average velocities. -/
def bend (x : ℕ → ℝ) (m N : ℕ) := x (m+N+N) - 2*x (m+N) + x m

theorem bendDerivative (A : Patch) (w : History) (m N : ℕ) :
    HasDerivAt (fun s => bend (fun n => displacement A w n s) m N)
      (bend (shiftSlope A w) m N) 0 :=
  ((smooth A w (m+N+N)).sub ((smooth A w (m+N)).const_mul 2)).add (smooth A w m)

/-- The exact difference of the two sums of current responses.
m indexes the first charge link. -/
def chargeBend (A : Patch) (w : History) (m N : ℕ) :=
  ((1/19) / initial A w) *
    ((∑ k ∈ Finset.range N, ChargeTurn.slope A w (m+N+k+1)) -
     (∑ k ∈ Finset.range N, ChargeTurn.slope A w (m+k+1)))

theorem chargeDerivative (p : polar (w 0)) (m N : ℕ) :
    HasDerivAt (fun s => bend (ChargeTurn.shift A w s) m N) (chargeBend A w m N) 0 := by
  have h := (ChargeRecovery.windowSlope (A:=A) p (m+N) N).sub
    (ChargeRecovery.windowSlope (A:=A) p m N)
  unfold chargeBend
  rw [mul_sub]
  apply h.congr_of_eventuallyEq
  exact Eventually.of_forall fun s => by simp only [bend,Pi.sub_apply]; ring

/-- An oscillation repeated at the two endpoints and midpoint cancels
exactly. No claim that the current preparation is periodic. -/
theorem removes (x y : ℕ → ℝ) (m N : ℕ) (a : y (m+N) = y m)
    (b : y (m+N+N) = y (m+N)) : bend (fun j => x j + y j) m N = bend x m N := by
  simp only [bend,b,a]
  ring

/-- Sharp deterministic error for bounded position jitter. -/
theorem jitter {x y : ℕ → ℝ} {B : ℝ} (m N : ℕ)
    (a : |x m - y m| ≤ B) (b : |x (m+N) - y (m+N)| ≤ B)
    (c : |x (m+N+N) - y (m+N+N)| ≤ B) :
    |bend x m N - bend y m N| ≤ 4*B := by
  unfold bend
  obtain ⟨u,v⟩ := abs_le.mp a
  obtain ⟨r,s⟩ := abs_le.mp b
  obtain ⟨j,k⟩ := abs_le.mp c
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem robust {x y : ℕ → ℝ} {B : ℝ} (m N : ℕ)
    (a : |x m - y m| ≤ B) (b : |x (m+N) - y (m+N)| ≤ B)
    (c : |x (m+N+N) - y (m+N+N)| ≤ B)
    (margin : 4*B < bend x m N) : 0 < bend y m N := by
  linarith only [margin,(abs_le.mp (jitter m N a b c)).2]

theorem signs (up : 0 < shiftSlope A w 2)
    (down : shiftSlope A w 4 < 0)
    (late : 0 < bend (shiftSlope A w) 3 1)
    (next : bend (shiftSlope A w) 1 2 < 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ),
      let x := fun n => displacement A w n s
      bend x 0 2 < 0 ∧ bend x 1 2 < 0 ∧ 0 < bend x 3 1 := by
  have early : bend (shiftSlope A w) 0 2 < 0 := by
    norm_num [bend,first]
    linarith
  have z (m N : ℕ) : bend (fun n => displacement A w n 0) m N = 0 := by
    simp [bend,displacement,fit,pair]
  filter_upwards [ChargeTurn.decreases (bendDerivative A w 0 2) (z _ _) early,
    ChargeTurn.decreases (bendDerivative A w 1 2) (z _ _) next,
    ChargeTurn.decreases (bendDerivative A w 3 1).neg
      (by simp only [Pi.neg_apply,z,neg_zero]) (neg_neg_of_pos late)] with s a b c
  exact ⟨a,b,neg_neg_iff_pos.mp c⟩


/-- Position in the frame of an independently registered profile. A moving
aperture is allowed. We keep both its interior and the omitted first moment. -/
def localMoment (A : Patch) (w : History) (n : ℕ) (s y : ℝ) (D : Patch) :=
  Matter.moment D (fun i => inwardChart i - y) (MixedOnset.packet A w s) (history s) n /
    initial A w

theorem movingWindow (p : polar (w 0)) (pos : 0 < initial A w) (n : ℕ)
    (s y : ℝ) (h : Bath (history s)) (D : Patch) :
    MixedOnset.position A w s n = y +
      (localMoment A w n s y (reach A n ∩ D) + localMoment A w n s y (reach A n \ D)) := by
  have b := MixedOnset.valid A w h
  have q := MixedOnset.amountEq p A s
  have total := bodyConserved b (n:=n) (Finset.Subset.refl _)
  have mass : (∑ i ∈ reach A n, excess (MixedOnset.packet A w s) (history s) n i) =
      initial A w := by
    simpa only [Matter.moment,one_mul] using total.trans q
  unfold MixedOnset.position Matter.center localMoment
  rw [q,← add_div]
  unfold Matter.moment
  rw [Finset.sum_inter_add_sum_sdiff]
  simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,mass]
  field_simp
  ring

/-- The control can move. No fixed origin, static detector aperture or
coincident field peaks are required. -/
def residual (A : Patch) (w : History) (n : ℕ) (s y : ℝ) (D : Patch) :=
  localMoment A w n s y (reach A n ∩ D) + localMoment A w n s y (reach A n \ D)

theorem matched (p : polar (w 0)) (pos : 0 < initial A w)
    (n : ℕ) (s y : ℝ) (h : Bath (history s)) (E F : Patch) :
    ChargeTurn.shift A w s n = displacement A w n s +
      (residual A w n s (y + displacement A w n s) E - residual A w n 0 y F) := by
  unfold ChargeTurn.shift residual
  rw [movingWindow p pos n s (y + displacement A w n s) h E,
    movingWindow p pos n 0 y environment.self_of_nhds.1 F]
  ring

/-- Adjacent equal blocks use every native acceleration, with triangular
weights. This identity does not assert that changing the averaging rule
leaves a nonconvergent measurement invariant. -/
theorem blocks (x : ℕ → ℝ) (m N : ℕ) :
    (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, accel x (m+j+k)) =
      bend x m N / Matter.H := by
  let v := fun n => x (n+1) - x n
  have a (p : ℕ) : (∑ k ∈ Finset.range N, accel x (p+k)) = (v (p+N)-v p) / Matter.H := by
    have row (k : ℕ) : accel x (p+k) =
        (v (p+(k+1)) - v (p+k)) / Matter.H := by
      unfold accel v
      simp only [← Nat.add_assoc]
      ring
    simp_rw [row]
    rw [← Finset.sum_div]
    exact congrArg (fun t : ℝ => t / Matter.H) (Finset.sum_range_sub (fun k => v (p+k)) N)
  simp_rw [a]
  rw [← Finset.sum_div,Finset.sum_sub_distrib]
  have b (p : ℕ) : ∑ j ∈ Finset.range N, v (p+j) = x (p+N) - x p := by
    simpa only [v,← Nat.add_assoc,Nat.add_zero] using Finset.sum_range_sub (fun j => x (p+j)) N
  simp_rw [show ∀ j, m+j+N = m+N+j from fun _ => by omega]
  rw [b,b]
  unfold bend
  ring

/-- Even allowing an affine drift plus any exactly repeating two-step
internal motion, positive acceleration cannot explain a negative bend. -/
theorem noPeriodicExplanation {x y z : ℕ → ℝ} (m N : ℕ)
    (same : ∀ j, x j = y j + z j)
    (period : ∀ j, z (j+N) = z j)
    (out : bend x m N < 0) :
    ∃ j < N, ∃ k < N, accel y (m+j+k) < 0 := by
  have t : bend y m N < 0 := by
    rw [← removes y z m N (period m) (period (m+N)),← funext same]
    exact out
  by_contra! h
  have g : 0 ≤ ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, accel y (m+j+k) :=
    Finset.sum_nonneg fun j hj => Finset.sum_nonneg fun k hk =>
      h j (Finset.mem_range.mp hj) k (Finset.mem_range.mp hk)
  rw [blocks] at g
  exact (div_neg_of_neg_of_pos t (by norm_num [Matter.H] : 0 < Matter.H)).not_ge g


/-- A spatially uniform brightening or dimming cannot imitate translation,
even without mirror symmetry. Both shifted copies must be kept. -/
theorem gainFree (zero : ∀ i ∉ D, f i = 0) (c : ℝ) (x : Shape) :
    fit (pad D) f (fun i => x i + c * f i) = fit (pad D) f x := by
  have a := shifted zero f e (by
    intro i hi; exact Finset.mem_union_left _ (Finset.mem_union_right _ hi))
  have b : (∑ i ∈ pad D, f i * f (i-e)) = ∑ i ∈ D, f i * f (i-e) := by
    symm
    apply Finset.sum_subset (by intro i hi; exact Finset.mem_union_left _ (Finset.mem_union_left _ hi))
    intro i _ hi
    rw [zero i hi,zero_mul]
  have z : pair (pad D) f (axis f) = 0 := by
    rw [response zero]
    simp only [div_mul_eq_mul_div,sub_mul,← Finset.sum_div,Finset.sum_sub_distrib]
    rw [← a,b]
    simp only [sub_eq_add_neg,mul_comm]
    ring
  have w (i : CubicSite) : axis f i * (x i + c * f i) =
      axis f i * x i + c * (f i * axis f i) := by ring
  unfold fit pair
  unfold pair at z
  simp only [w,Finset.sum_add_distrib,← Finset.mul_sum,z,mul_zero,add_zero]

/-- Full coordinate labels, with both native time steps in the denominator.
The external observer conversion is applied as a separate multiplier. -/
def blockRate (x : ℕ → ℝ) (m N : ℕ) :=
  2 * bend x m N / ((N:ℝ)^2 * Matter.H)

theorem blockMean (x : ℕ → ℝ) (m N : ℕ) :
    blockRate x m N =
      2 * (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, accel x (m+j+k)) / (N:ℝ)^2 := by
  rw [blocks]
  unfold blockRate
  ring

/-- Keep the full physical multiplier inside the error budget even when
the mesh, radius, source conversion and window all change. -/
theorem blockError {x y : ℕ → ℝ} {B : ℝ} (m N : ℕ) (W : ℝ)
    (a : |x m - y m| ≤ B) (b : |x (m+N) - y (m+N)| ≤ B)
    (c : |x (m+N+N) - y (m+N+N)| ≤ B) :
    |W * blockRate x m N - W * blockRate y m N| ≤
      8 * |W| * B / ((N:ℝ)^2 * Matter.H) := by
  have j := jitter m N a b c
  rw [← mul_sub,abs_mul]
  unfold blockRate
  rw [← sub_div,← mul_sub,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_nonneg (by unfold Matter.H; positivity : 0 ≤ (N:ℝ)^2 * Matter.H),
    ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by unfold Matter.H; positivity)
  nlinarith only [mul_le_mul_of_nonneg_left j (abs_nonneg W)]

theorem sameLimit {ι : Type} {F : Filter ι}
    (x y : ι → ℕ → ℝ) (m N : ι → ℕ) (W B : ι → ℝ) {K : ℝ}
    (bound : ∀ᶠ i in F, ∀ j, j ≤ 2 →
      |x i (m i + j*N i) - y i (m i + j*N i)| ≤ B i)
    (small : Tendsto (fun i => 8 * |W i| * B i / ((N i:ℝ)^2 * Matter.H)) F (𝓝 0))
    (cal : Tendsto (fun i => W i * blockRate (x i) (m i) (N i)) F (𝓝 K)) :
    Tendsto (fun i => W i * blockRate (y i) (m i) (N i)) F (𝓝 K) := by
  have h : Tendsto (fun i => W i * blockRate (x i) (m i) (N i) -
      W i * blockRate (y i) (m i) (N i)) F (𝓝 0) := by
    apply squeeze_zero_norm' _ small
    filter_upwards [bound] with i hi
    rw [Real.norm_eq_abs]
    apply blockError
    · simpa using hi 0 (by decide)
    · simpa using hi 1 (by decide)
    · simpa only [two_mul,← Nat.add_assoc] using hi 2 (by decide)
  have d := cal.sub h
  rw [sub_zero] at d
  exact d.congr (fun i => by simp)


/-- Link n spans fields n and n+1. At field 1+j interpolate the two
bracketing links j and j+1 with the same weight at every reading. -/
def bracket (x : ℕ → ℝ) (t : ℝ) (j : ℕ) := (1-t)*x j + t*x (j+1)

theorem chargeInward (p : polar (w 0)) (q : polar (w 1)) {s : ℝ}
    (b : Bath (history s)) (r : ChargeRecovery.recovered (ChargeTurn.shift A w s))
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    0 < bend (bracket (ChargeTurn.shift A w s) t) 0 2 := by
  let x := ChargeTurn.shift A w s
  have z : x 0 = 0 := by
    unfold x ChargeTurn.shift MixedOnset.position
    rw [positionStart p,positionStart p,sub_self]
  have y : x 1 = 0 := sub_eq_zero.mpr (positionOne p q A b)
  change ChargeRecovery.recovered x at r
  have a : 0 < x 4 - 2*x 2 + x 0 := by linarith only [r.1,r.2.1,r.2.2.1,z]
  have d : 0 < x 5 - 2*x 3 + x 1 := by linarith only [r.1,r.2.1,r.2.2.2.2.1,y]
  change 0 < bend (bracket x t) 0 2
  norm_num only [bend,bracket,Nat.reduceAdd]
  rcases ht.eq_or_lt with e|e
  · rw [← e]; linarith
  · linarith only [mul_nonneg (sub_nonneg.mpr hu) a.le,mul_pos e d]

/-- The relative acceleration of the residual exceeds the entire positive
charge reading. The signed center cannot stand in for the profile here. -/
theorem opposite (p : polar (w 0)) (q : polar (w 1))
    (prior : ∀ᶠ s : ℝ in 𝓝[>] 0, ChargeRecovery.recovered (ChargeTurn.shift A w s))
    (up : 0 < shiftSlope A w 2) (down : shiftSlope A w 4 < 0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      let x := fun n => displacement A w n s
      let y := bracket (ChargeTurn.shift A w s) t
      bend x 0 2 < 0 ∧ 0 < bend y 0 2 ∧ bend y 0 2 < bend (fun n => y n - x n) 0 2 := by
  have early : bend (shiftSlope A w) 0 2 < 0 := by
    norm_num [bend,first]
    linarith
  filter_upwards [prior, environment.filter_mono nhdsWithin_le_nhds,
    ChargeTurn.decreases (bendDerivative A w 0 2)
      (by simp [bend,displacement,fit,pair]) early] with s r b out
  intro t ht hu
  refine ⟨out,chargeInward p q b.1 r ht hu,?_⟩
  simp only [bend] at out ⊢
  linarith only [out]

end LightDeflection.CoreFit
