import LightDeflection.BackgroundScale
noncomputable section
namespace LightDeflection.MatchedResponse
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Joint
open LightDeflection.Dynamic.Flyby.Modes (setup)
open LightDeflection.PairReflection (cells field variation chargeSum pairing contrast cost)
set_option maxHeartbeats 1000000
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic.Flyby LightDeflection.Matter
open scoped LeanEinstein.Stage2
open PairReflection (Field stationary)
open SignedCoefficient (covers response arc)
open PulseDistance (left)

/-- Rotation part of the measured variation, with zero rotation at a node. -/
def rate (x y : ℂ) := (star x * y).im / Complex.normSq x
def turn (x : ℂ) (h : ℝ) := Complex.I * (h : ℂ) * x

theorem normal (x y : ℂ) : Complex.normSq x * rate x y = (star x * y).im := by
  by_cases h : x = 0
  · simp [h]
  exact mul_div_cancel₀ _ (ne_of_gt (Complex.normSq_pos.mpr h))

theorem optimal (x y : ℂ) (h : ℝ) :
    Complex.normSq (y - turn x (rate x y)) ≤ Complex.normSq (y - turn x h) := by
  have e := normal x y
  have z := mul_nonneg (Complex.normSq_nonneg x) (sq_nonneg (h - rate x y))
  generalize rate x y = a at *
  simp [turn, Complex.normSq_apply, Complex.mul_re, Complex.mul_im] at e z ⊢
  linarith only [z,congrArg (fun t => 2*(h-a)*t) e]

def spin (f : Field) (h : CubicSite → Fin 3 → ℝ) : Field :=
  fun i u => turn (f i u) (h i u)
def rates (f g : Field) := fun i u => rate (f i u) (g i u)

theorem leastCost (D : Patch) (f g : Field) (h : CubicSite → Fin 3 → ℝ) :
    cost D (g - spin f (rates f g)) ≤ cost D (g - spin f h) := by
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun d _ =>
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => ?_) (abs_nonneg _)
  exact add_le_add (optimal _ _ _) (optimal _ _ _)

/-- Only a difference of rotations contributes to the current. -/
theorem gradient (D : Patch) (f : Field) (h : CubicSite → Fin 3 → ℝ) :
    pairing D f (spin f h) =
      ∑ i ∈ D, ∑ d : C19Neighbor,
        (Release.axis (nb i d) - Release.axis i) * c19Weight d *
          (-(1/361:ℝ) * ∑ u : Fin 3,
            (h (nb i d) u - h i u) * (star (f i u)*f (nb i d) u).re) := by
  unfold PairReflection.pairing
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun d _ =>
    congrArg (_ * ·) (congrArg (_ * ·) (Finset.sum_congr rfl fun u _ => ?_))
  simp [spin,turn,Complex.mul_re,Complex.mul_im]
  ring

def part (f g : Field) := spin f (rates f g)
def err (D : Patch) (f g : Field) := Real.sqrt (cost D f * cost D (g - part f g)) / 361

theorem errorBound (D : Patch) (f g : Field) :
    |pairing D f g - pairing D f (part f g)| ≤ err D f g := by
  have z := PairReflection.squarePrice (PairReflection.costPos D f)
    (PairReflection.costPos D (g - part f g)) (M := pairing D f (g - part f g))
    (fun _ h => PairReflection.price _ _ _ h)
  have e := Real.sqrt_le_sqrt z
  rw [Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 361),
    PairReflection.splitRight] at e
  unfold err
  linarith only [e]

/-- Away from a node, the omitted variation is purely radial. -/
def radial (x y : ℂ) := (star x*y).re / Complex.normSq x
theorem residual (x y : ℂ) (hx : x ≠ 0) :
    y - turn x (rate x y) = (radial x y : ℂ) * x := by
  have n : Complex.normSq x ≠ 0 := (Complex.normSq_pos.mpr hx).ne'
  have e := normal x y
  have d : Complex.normSq x * radial x y = (star x*y).re := mul_div_cancel₀ _ n
  generalize rate x y = a at *
  generalize radial x y = b at *
  apply Complex.ext <;> simp [turn,Complex.mul_re,Complex.mul_im] <;>
    apply mul_left_cancel₀ n
  · simp [Complex.normSq_apply,Complex.mul_im,Complex.mul_re] at e d
    rw [Complex.normSq_apply]
    linear_combination x.im * e - x.re * d
  · simp [Complex.normSq_apply,Complex.mul_im,Complex.mul_re] at e d
    rw [Complex.normSq_apply]
    linear_combination -x.re * e - x.im * d

/-- The radial terms multiply the existing bond current. If either
endpoint is dark, retain its full variation against the other site. -/
def leakage (x y p q : ℂ) : ℝ :=
  if x = 0 then (star p*y).im else if y = 0 then (star x*q).im else
    (radial x p + radial y q) * (star x*y).im

theorem bond (x y p q : ℂ) :
    (star x*(q - turn y (rate y q)) + star (p - turn x (rate x p))*y).im =
      leakage x y p q := by
  by_cases hx : x = 0
  · simp [leakage,hx,turn]
  by_cases hy : y = 0
  · simp [leakage,hx,hy,turn]
  rw [residual x p hx,residual y q hy]
  simp [leakage,hx,hy,Complex.mul_re,Complex.mul_im]
  ring

def signedLeak (D : Patch) (f g : Field) :=
  ∑ i ∈ D, ∑ d : C19Neighbor,
    (Release.axis (nb i d) - Release.axis i) * c19Weight d *
      (-(1/361:ℝ) * ∑ u : Fin 3,
        leakage (f i u) (f (nb i d) u) (g i u) (g (nb i d) u))

theorem remainder (D : Patch) (f g : Field) :
    pairing D f g - pairing D f (part f g) = signedLeak D f g := by
  rw [← PairReflection.splitRight]
  unfold PairReflection.pairing signedLeak
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun d _ =>
    congrArg (_ * ·) (congrArg (_ * ·) (Finset.sum_congr rfl fun u _ => ?_))
  exact bond _ _ _ _

def current (j : CubicSite) (a : ℝ) (k : ℕ) :=
  let f := field j a 0 k 0
  let g := contrast j (variation j a 0 k)
  19 / (2 * chargeSum j 0) * pairing (cells j k) f (part f g)

def width (j : CubicSite) (a : ℝ) (k : ℕ) :=
  19 / (2 * chargeSum j 0) *
    err (cells j k) (field j a 0 k 0) (contrast j (variation j a 0 k))

theorem endpoint {j : CubicSite} (hj : 0 < lateral j) (a : ℝ) (k : ℕ) :
    |stationary j a k - current j a k| ≤ width j a k := by
  have q := PairReflection.positive hj
  have z : 0 < 19 / (2 * chargeSum j 0) := by positivity
  unfold stationary current width
  dsimp only
  rw [← mul_sub,abs_mul,abs_of_pos z]
  exact mul_le_mul_of_nonneg_left (errorBound _ _ _) z.le

def factor (j : CubicSite) (n N : ℕ) :=
  ((lateral j:ℝ)+1)^2 * (Receiver.legTime 76 n / Ranging.rate)^2 / (N:ℝ)
def center (j : CubicSite) (a : ℝ) (m N n : ℕ) :=
  factor j n N * (current j a (m+N) - current j a m)
def radius (j : CubicSite) (a : ℝ) (m N n : ℕ) :=
  factor j n N * (width j a (m+N) + width j a m)

/-- Both endpoints of the same unpushed release. No small-amplitude limit. -/
theorem matter (p : Sample) {j : CubicSite} (hj : 0 < lateral j)
    (a : ℝ) (m N : ℕ) (hn : 0 < N) (same : p.p = Passage.record hj a 0 m N hn)
    (n : ℕ) : |Passage.timed p n - center j a m N n| ≤ radius j a m N n := by
  have r : 0 ≤ factor j n N := by unfold factor; positivity
  have e : Passage.timed p n - center j a m N n = factor j n N *
      ((stationary j a (m+N) - current j a (m+N)) - (stationary j a m - current j a m)) := by
    rw [PulseBalance.endpointTarget p hj a m N hn same n]
    unfold center factor
    ring
  rw [e,abs_mul,abs_of_nonneg r]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (add_le_add (endpoint hj a (m+N)) (endpoint hj a m))) r

def driftLeak (j : CubicSite) (a : ℝ) (k : ℕ) :=
  19 / (2 * chargeSum j 0) *
    signedLeak (cells j k) (field j a 0 k 0) (contrast j (variation j a 0 k))

theorem fullCalibration (p : Sample) {j : CubicSite} (hj : 0 < lateral j)
    (a : ℝ) (m N : ℕ) (hn : 0 < N) (same : p.p = Passage.record hj a 0 m N hn)
    (n : ℕ) :
    Passage.timed p n = center j a m N n +
      factor j n N * (driftLeak j a (m+N) - driftLeak j a m) := by
  have decomp (k : ℕ) : stationary j a k = current j a k + driftLeak j a k := by
    unfold stationary current driftLeak
    dsimp only
    rw [← remainder]
    ring
  rw [PulseBalance.endpointTarget p hj a m N hn same n,decomp,decomp]
  unfold center factor
  ring

/-- Actual support and signed running means of the folded four-plane response. -/
def size (p : Sample) (l : CubicSite) :=
  (left p l).sup (fun i => (depth i).natAbs) + 1
def windows (p : Sample) (l : CubicSite) := Finset.Icc 1 (size p l)
theorem existsWindow (p : Sample) (l : CubicSite) : (windows p l).Nonempty :=
  ⟨1,Finset.mem_Icc.mpr ⟨le_rfl,Nat.succ_le_succ (Nat.zero_le _)⟩⟩

def mean (p : Sample) (l : CubicSite) (m : ℕ) :=
  (∑ k ∈ Finset.range m, SignedCoefficient.response p l k) / (m:ℝ)
def lower (p : Sample) (l : CubicSite) :=
  arc ((size p l:ℝ)/p.x.b) * (windows p l).inf' (existsWindow p l) (mean p l)
def upper (p : Sample) (l : CubicSite) :=
  arc ((size p l:ℝ)/p.x.b) * (windows p l).sup' (existsWindow p l) (mean p l)

theorem light (p : Sample) (l : CubicSite) (run : p.x.j = setup l)
    (side : p.x.b = lateral l) :
    lower p l ≤ Passage.beam p ∧ Passage.beam p ≤ upper p l := by
  have cv : covers p l (size p l) := fun i hi =>
    Nat.lt_succ_of_le (Finset.le_sup (f:=fun i => (depth i).natAbs) hi)
  constructor
  · have h := SignedCoefficient.slab p l run side cv (-1)
      ((windows p l).inf' (existsWindow p l) (mean p l)) 0 le_rfl (by
        intro m hm
        by_cases z : m = 0
        · simp [z]
        have mp := Nat.pos_of_ne_zero z
        have w : m ∈ windows p l := Finset.mem_Icc.mpr ⟨mp,hm⟩
        have e := Finset.inf'_le (mean p l) w
        rw [mean,le_div_iff₀ (by positivity : (0:ℝ) < m)] at e
        linarith only [e])
    rw [zero_div] at h
    unfold lower
    linarith only [h]
  · have h := SignedCoefficient.slab p l run side cv 1
      ((windows p l).sup' (existsWindow p l) (mean p l)) 0 le_rfl (by
        intro m hm
        by_cases z : m = 0
        · simp [z]
        have mp := Nat.pos_of_ne_zero z
        have w : m ∈ windows p l := Finset.mem_Icc.mpr ⟨mp,hm⟩
        have e := Finset.le_sup' (mean p l) w
        rw [mean,div_le_iff₀ (by positivity : (0:ℝ) < m)] at e
        linarith only [e])
    rw [zero_div] at h
    unfold upper
    linarith only [h]

/-- A common reference sample with additive corrections in converted units.
The corrections are inputs, never set by the desired ratio. -/
structure Reading (a : ℝ) where
  p : Sample
  j : CubicSite
  l : CubicSite
  m : ℕ
  N : ℕ
  n : ℕ
  ω : ℝ
  dK : ℝ
  dL : ℝ
  hj : 0 < lateral j
  hn : 0 < N
  same : p.p = Passage.record hj a 0 m N hn
  run : p.x.j = setup l
  side : p.x.b = lateral l
  align : Ranging.Aligned p n

namespace Reading
variable {a : ℝ} (r : Reading a)

def K := Release.conversion r.n * material r.p + r.dK
def L := Release.conversion r.n * optical r.p r.ω + r.dL
def kLow := 1 / Real.sqrt 2 * ((center r.j a r.m r.N r.n - radius r.j a r.m r.N r.n) / 4) + r.dK
def kHigh := 1 / Real.sqrt 2 * ((center r.j a r.m r.N r.n + radius r.j a r.m r.N r.n) / 4) + r.dK
def lLow := 1 / Real.sqrt 2 * lower r.p r.l + r.dL
def lHigh := 1 / Real.sqrt 2 * upper r.p r.l + r.dL

theorem calibration : r.kLow ≤ r.K ∧ r.K ≤ r.kHigh := by
  have sm : Passage.Smooth r.p.p := by
    rw [r.same]
    exact (Passage.recordData r.hj a 0 r.m r.N r.hn).1
  obtain ⟨lo,hi⟩ := abs_le.mp (matter r.p r.hj a r.m r.N r.hn r.same r.n)
  unfold K kLow kHigh
  rw [Passage.matterLaw r.p r.align sm]
  constructor <;> refine add_le_add ?_ le_rfl <;>
    apply mul_le_mul_of_nonneg_left _ (by positivity) <;> linarith only [lo,hi]

theorem deflection : r.lLow ≤ r.L ∧ r.L ≤ r.lHigh := by
  have w := light r.p r.l r.run r.side
  unfold L lLow lHigh
  rw [Passage.opticalLaw r.p r.align]
  exact ⟨add_le_add (mul_le_mul_of_nonneg_left w.1 (by positivity)) le_rfl,
    add_le_add (mul_le_mul_of_nonneg_left w.2 (by positivity)) le_rfl⟩

theorem gap :
    r.lLow - 4*r.kHigh ≤ r.L - 4*r.K ∧ r.L - 4*r.K ≤ r.lHigh - 4*r.kLow := by
  obtain ⟨lo,hi⟩ := r.calibration
  obtain ⟨u,v⟩ := r.deflection
  constructor <;> linarith only [lo,hi,u,v]

variable {ι : Type} {F : Filter ι} (q : ι → Reading a) {k l : ℝ}

/-- The ratio is taken only after independent, positive mass calibration. -/
theorem coefficient (pos : 0 < k)
    (u : Tendsto (fun i => (q i).kLow) F (𝓝 k))
    (v : Tendsto (fun i => (q i).kHigh) F (𝓝 k))
    (s : Tendsto (fun i => (q i).lLow) F (𝓝 l))
    (t : Tendsto (fun i => (q i).lHigh) F (𝓝 l)) :
    Tendsto (fun i => (q i).L / (q i).K) F (𝓝 (l / k)) := by
  have m := tendsto_of_tendsto_of_tendsto_of_le_of_le u v
    (fun i => (q i).calibration.1) (fun i => (q i).calibration.2)
  have x := tendsto_of_tendsto_of_tendsto_of_le_of_le s t
    (fun i => (q i).deflection.1) (fun i => (q i).deflection.2)
  exact x.div m pos.ne'

theorem excludes [F.NeBot] (mass : Tendsto (fun i => (q i).K) F (𝓝 k))
    (pos : 0 < k) {ε : ℝ} (e : 0 < ε)
    (sep : ∀ᶠ i in F, ε ≤ (q i).lLow - 4*(q i).kHigh ∨
      (q i).lHigh - 4*(q i).kLow ≤ -ε) :
    ¬ Tendsto (fun i => (q i).L / (q i).K) F (𝓝 4) := by
  intro h
  have d := ((h.sub_const 4).mul mass).abs
  rw [sub_self,zero_mul,abs_zero] at d
  obtain ⟨i,hi,w,z⟩ := (sep.and ((d.eventually (gt_mem_nhds e)).and
    (mass.eventually_ne pos.ne'))).exists
  change |((q i).L / (q i).K - 4) * (q i).K| < ε at w
  rw [sub_mul,div_mul_cancel₀ _ z] at w
  obtain ⟨f,g⟩ := abs_lt.mp w
  obtain ⟨b,c⟩ := (q i).gap
  rcases hi with hi | hi <;> linarith only [hi,b,c,f,g]

end Reading

end LightDeflection.MatchedResponse
