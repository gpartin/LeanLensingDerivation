import LightDeflection.PulseResponse
noncomputable section
namespace LightDeflection.PulseTail
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.Joint LightDeflection.Accumulated
open LightDeflection.OpticalReflection (Estimate)
set_option maxHeartbeats 650000


abbrev Line := Accumulated.Trace

/-- The two time diagonals remaining at the recording boundary. -/
def boundary (x y F : Line) (n : ℕ) :=
  dotR (y (n+1) - x n) (travel F n) + dotR (y n - x (n+1)) (travel F (n+1))

def swing (y : Line) (k : ℕ) := 2 * (y k - y (k+2))
def passage (y F : Line) (k : ℕ) := dotR (swing y k) (travel F (k+1))

theorem cancel (x y F : Line) (n : ℕ) :
    one x y F n + one x y F (n+1) =
      passage y F n + (boundary x y F (n+1) - boundary x y F n) := by
  unfold one passage swing boundary side Accumulated.together
  rw [travelStep F (n+1),travelStep F n]
  simp only [dotR,two_mul,star_add,add_mul,sub_mul,mul_add,Complex.add_re,Complex.sub_re]
  ring

/-- No final-rest, decay or population assumption. -/
theorem collapse (x y F : Line) (N : ℕ) :
    (∑ k ∈ Finset.range N, dotR (weight x y N k) (F k)) =
      (∑ k ∈ Finset.range N, passage y F k) + boundary x y F N := by
  have z : boundary x y F 0 = 0 := by simp [boundary,travel,dotR]
  rw [← Accumulated.integrated]
  simp_rw [cancel]
  rw [Finset.sum_add_distrib,Finset.sum_range_sub,z,sub_zero]

/-- Squared length of the real projection of v onto u. -/
def visible (u v : ℂ) := (dotR u v)^2 / Complex.normSq u

theorem discount (u v : ℂ) : visible u v ≤ Complex.normSq v := by
  by_cases h : u = 0
  · simpa [visible,h] using Complex.normSq_nonneg v
  have p : 0 < Complex.normSq u :=
    lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm (mt Complex.normSq_eq_zero.mp h))
  exact (div_le_iff₀ p).mpr (by rw [mul_comm]; exact (Estimate.diagonal u v).product)

theorem projected (u v : ℂ) :
    Estimate (dotR u v) (Complex.normSq u) (visible u v) := by
  by_cases h : u = 0
  · simp [h,dotR,visible]; exact Estimate.empty
  have p : 0 < Complex.normSq u :=
    lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm (mt Complex.normSq_eq_zero.mp h))
  refine ⟨p.le,div_nonneg (sq_nonneg _) p.le,?_⟩
  intro z _
  unfold visible
  apply le_of_mul_le_mul_right _ p
  rw [add_mul,div_mul_cancel₀ _ p.ne']
  nlinarith only [sq_nonneg (z * Complex.normSq u - |dotR u v|), sq_abs (dotR u v)]

/-- Retain only the signed interior sum before K. The final normalization
and all detector positions are those of the full record. -/
def early (y F : Line) (N K : ℕ) :=
  ∑ k ∈ Finset.range N, if k < K then passage y F k else 0

def fieldCost (x y : Line) (N K : ℕ) :=
  (∑ k ∈ Finset.range N, if k < K then 0 else Complex.normSq (swing y k)) +
    (Complex.normSq (y (N+1) - x N) + Complex.normSq (y N - x (N+1)))

def signalCost (x y F : Line) (N K : ℕ) :=
  (∑ k ∈ Finset.range N, if k < K then 0 else visible (swing y k) (travel F (k+1))) +
    (visible (y (N+1) - x N) (travel F N) + visible (y N - x (N+1)) (travel F (N+1)))

theorem late (x y F : Line) (N K : ℕ) :
    Estimate ((∑ k ∈ Finset.range N, dotR (weight x y N k) (F k)) - early y F N K)
      (fieldCost x y N K) (signalCost x y F N K) := by
  rw [collapse,add_sub_right_comm]
  unfold early fieldCost signalCost
  rw [← Finset.sum_sub_distrib]
  apply Estimate.combine
  · apply Estimate.total
    intro k _
    by_cases h : k < K
    · simp only [ite_eq_left h,sub_self]; exact Estimate.empty
    · simp only [ite_eq_right h,sub_zero]; exact projected _ _
  · exact (projected _ _).combine (projected _ _)

def control (x : Shot) := OpticalReflection.wave x.j 0
def force (x : Shot) := oddPart x.b (PulseResponse.channel x.j PulseResponse.together)

theorem shared (x : Shot) : oddDrive x = force x := by
  rw [oddDrive,PulseResponse.allForces]; rfl

def kept (x : Shot) (K : ℕ) : Cost := fun i j =>
  early (Accumulated.trace (control x) j) (Accumulated.trace (force x) i) x.N K
def background (x : Shot) (K : ℕ) : Cost := fun i j =>
  fieldCost (Accumulated.trace (control x) i) (Accumulated.trace (control x) j) x.N K
def change (x : Shot) (K : ℕ) : Cost := fun i j =>
  signalCost (Accumulated.trace (control x) i) (Accumulated.trace (control x) j)
    (Accumulated.trace (force x) i) x.N K

theorem bond (x : Shot) (K : ℕ) (i j : CubicSite) :
    Estimate (action (control x) (force x) x.N i j - kept x K i j)
      (background x K i j) (change x K i j) :=
  late (Accumulated.trace (control x) i) (Accumulated.trace (control x) j)
    (Accumulated.trace (force x) i) x.N K

def partialBond (x : Shot) (K : ℕ) : Flyby.Bond := fun i d =>
  c19Weight d * ((kept x K i (nb i d) - kept x K (nb i d) i)/2)

def plane (x : Shot) (K : ℕ) (t : ℤ) :=
  Flyby.plane (OpticalReflection.screen x) t (offset x.b) (partialBond x K) /
    Carrier.net x.j 0 x.N t mass

theorem receiver (x : Shot) (K : ℕ) (t : ℤ) :
    Estimate (atPlane x t - plane x K t) (planeCost x t (background x K))
      (planeCost x t (change x K)) := by
  rw [atPlane,shared,plane,← sub_div,div_eq_inv_mul]
  unfold planeCost
  apply Estimate.scale
  unfold Flyby.plane
  rw [← Finset.sum_sub_distrib]
  apply Estimate.total
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Estimate.total
  intro d _
  split
  · rw [← mul_sub]
    apply Estimate.scale
    unfold Accumulated.accumulated partialBond Accumulated.bondCost
    rw [← mul_sub,← sub_div,← mul_div_assoc,← div_mul_eq_mul_div,sub_sub_sub_comm]
    exact ((bond x K i (nb i d)).diff (bond x K (nb i d) i)).scale _
  · rw [sub_zero]; exact Estimate.empty

def segment {x : Shot} (u : Span x) (K : ℕ) :=
  (plane x K u.hi - plane x K u.lo) / Flyby.separation u.lo u.hi

theorem slope {x : Shot} (u : Span x) (K : ℕ) :
    Estimate (span u - segment u K) (spanCost u (background x K))
      (spanCost u (change x K)) := by
  rw [span,segment,← sub_div,div_eq_inv_mul,sub_sub_sub_comm]
  exact ((receiver x K u.hi).diff (receiver x K u.lo)).scale _

def prefixTurn (a : Sample) (K : ℕ) :=
  (a.x.b:ℝ) * (segment a.incoming K - segment a.outgoing K)

def price (a : Sample) (K : ℕ) :=
  totalCost a (background a.x K) * totalCost a (change a.x K)

theorem protection (a : Sample) (K : ℕ) :
    (light a - prefixTurn a K)^2 ≤ price a K := by
  rw [Accumulated.light,prefixTurn,← mul_sub,sub_sub_sub_comm]
  exact (((slope a.incoming K).diff (slope a.outgoing K)).scale (a.x.b:ℝ)).product

theorem reversalCost (a : Sample) (K : ℕ) (h : 0 ≤ prefixTurn a K) (r : light a ≤ 0) :
    prefixTurn a K ^ 2 ≤ price a K := by
  apply le_trans _ (protection a K)
  nlinarith only [mul_nonpos_of_nonpos_of_nonneg r h,sq_nonneg (light a)]

theorem survive (a : Sample) (K : ℕ) (h : 0 < prefixTurn a K)
    (t : price a K < prefixTurn a K ^ 2) : 0 < light a :=
  lt_of_not_ge fun r => t.not_ge (reversalCost a K h.le r)

theorem physical (a : Sample) (K : ℕ) {n : ℕ} (h : Ranging.Aligned a n) (ω : ℝ) :
    |Release.conversion n * optical a ω - (1 / Real.sqrt 2) * prefixTurn a K| ≤
      (1 / Real.sqrt 2) * Real.sqrt (price a K) := by
  rw [PulseResponse.physical a h,← PulseResponse.split,← mul_sub,abs_mul,
    abs_of_pos (by positivity : 0 < 1 / Real.sqrt 2)]
  exact mul_le_mul_of_nonneg_left
    ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt (protection a K))) (by positivity)

/-- Compare full windows. Cutoffs may vary, with no exchange of limits. -/
theorem persistence {ι : Type} {l : Filter ι} [l.NeBot] {p : ι → Sample}
    {K mesh : ι → ℕ} {ω : ι → ℝ} {D A L : ℝ}
    (aligned : ∀ᶠ i in l, Ranging.Aligned (p i) (mesh i))
    (main : Tendsto (fun i => prefixTurn (p i) (K i)) l (𝓝 A))
    (tail : Tendsto (fun i => price (p i) (K i)) l (𝓝 D))
    (measured : Tendsto (fun i => Release.conversion (mesh i) * optical (p i) (ω i)) l (𝓝 L)) :
    |L - (1 / Real.sqrt 2) * A| ≤ (1 / Real.sqrt 2) * Real.sqrt D := by
  apply le_of_tendsto_of_tendsto
    (measured.sub (main.const_mul (1 / Real.sqrt 2))).abs
    (tail.sqrt.const_mul (1 / Real.sqrt 2))
  filter_upwards [aligned] with i h
  exact physical _ _ h _

/-- The part of the wave response that changes sign under reflection. -/
def delta (x : Shot) (n : ℕ) (i : CubicSite) :=
  travel (Accumulated.trace (force x) i) n

theorem oddResponse (x : Shot) (n : ℕ) (i : CubicSite) :
    delta x n i =
      oddPart x.b (twiceSummed (OpticalReflection.sensitivity x.j)) n i := by
  change twiceSummed (force x) n i = _
  rw [← shared]
  simp only [oddDrive,twiceSummed,oddPart,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_sub_distrib]

theorem same (x : Shot) (n : ℕ) (i : CubicSite) :
    control x n (mirror x.b i) = control x n i := by
  have e := congrFun (congrFun (OpticalReflection.control x) n) i
  change (control x n i + control x n (mirror x.b i))/2 = control x n i at e
  have h := (div_eq_iff (by norm_num : (2:ℂ) ≠ 0)).mp e
  exact add_left_cancel (a:=control x n i) (h.trans (by ring))

def brightness (x : Shot) (n : ℕ) (i : CubicSite) :=
  4 * dotR (control x n i) (delta x n i)

theorem contrast (x : Shot) (n : ℕ) (i : CubicSite) :
    HasDerivAt (fun s => Complex.normSq (OpticalReflection.wave x.j s n i) -
      Complex.normSq (OpticalReflection.wave x.j s n (mirror x.b i))) (brightness x n i) 0 := by
  have h := (squaredResponse (OpticalReflection.response x.j n i)).fun_sub
    (squaredResponse (OpticalReflection.response x.j n (mirror x.b i)))
  convert h using 1
  unfold brightness
  rw [oddResponse]
  have m : OpticalReflection.wave x.j 0 n (mirror x.b i) = OpticalReflection.wave x.j 0 n i :=
    same x n i
  rw [m]
  simp [control,oddPart,dotR,Complex.mul_re,Complex.div_ofNat_re,Complex.div_ofNat_im]
  ring

def tandemShot (j : CubicSite) (N : ℕ) : Shot :=
  ⟨setup j,lateral j,tandemSymmetry j,N⟩

theorem earlyPositive (j : CubicSite) (hj : 0 < lateral j) (N : ℕ) :
    0 < brightness (tandemShot j N) 3 (innerHit j) := by
  have h := innerHitPos j
  have a := powerDifferential j (innerHit j) (by omega) (by omega)
  have b := powerDifferential j (mirror (lateral j) (innerHit j))
    (by rw [sameDepth]; omega) (by simp [lateral,mirror] at h ⊢; omega)
  rw [← (contrast (tandemShot j N) 3 (innerHit j)).deriv]
  change 0 < deriv (fun s => Complex.normSq (launchField j s 3 (innerHit j)) -
    Complex.normSq (launchField j s 3 (mirror (lateral j) (innerHit j)))) 0
  rw [(a.fun_sub b).deriv]
  exact sub_pos.mpr (powerStrict hj)

/-- Two real projections give the complete local readout wherever
the reference carrier is nonzero. No division at a dark site. -/
theorem resolve (w z v : ℂ) :
    Complex.normSq z * dotR w v =
      dotR w z * dotR z v + dotR w (Complex.I*z) * dotR (Complex.I*z) v := by
  simp [dotR,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

def phasePart (x : Shot) (n : ℕ) (i : CubicSite) :=
  dotR (Complex.I * control x n i) (delta x n i)

theorem localReading (x : Shot) (i j : CubicSite) (k : ℕ) :
    let w := swing (Accumulated.trace (control x) j) k
    let z := control x (k+1) i
    4 * Complex.normSq z *
        passage (Accumulated.trace (control x) j) (Accumulated.trace (force x) i) k =
      dotR w z * brightness x (k+1) i +
      4 * dotR w (Complex.I*z) * phasePart x (k+1) i := by
  dsimp only [passage,brightness,phasePart,delta]
  rw [mul_assoc,resolve]
  ring

private theorem linkSign {a p b q : ℝ} (pos : 0 < a) (e : a * p = b + q) :
    0 < p ↔ -b < q := by
  rw [← mul_pos_iff_of_pos_left pos,e]
  constructor <;> intro h <;> linarith only [h]

theorem positiveLink (x : Shot) (i j : CubicSite) (k : ℕ) (hb : 0 < brightness x (k+1) i) :
    let w := swing (Accumulated.trace (control x) j) k
    let z := control x (k+1) i
    0 < passage (Accumulated.trace (control x) j) (Accumulated.trace (force x) i) k ↔
      -(dotR w z * brightness x (k+1) i) < 4 * dotR w (Complex.I*z) * phasePart x (k+1) i := by
  have nz : control x (k+1) i ≠ 0 := by
    intro h
    simp [brightness,h,dotR] at hb
  have pos : 0 < 4 * Complex.normSq (control x (k+1) i) :=
    mul_pos (by norm_num) (Complex.normSq_pos.mpr nz)
  exact linkSign pos (localReading x i j k)

end LightDeflection.PulseTail
