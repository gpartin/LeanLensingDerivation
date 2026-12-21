import LightDeflection.PulseFlyby
noncomputable section
namespace LightDeflection.PulseBalance
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.Joint
open LightDeflection.OpticalReflection (Estimate)
set_option maxHeartbeats 900000

open LightDeflection.PulseFlyby (route project energy moment onPath)
open LightDeflection.OpticalReflection (screen transfer wave asymmetric)
abbrev Field := Modes.Field

/-- The unpushed two-site measurement in the Newton link chart. -/
def linkMean (j : CubicSite) (a : ℝ) (m N : ℕ) (s : ℝ) :=
  (∑ k ∈ Finset.range N,
    Matter.accel (Matter.path (Matter.outward j) j Matter.inwardChart a 0 s) (m+k)) / (N:ℝ)

theorem chart {j : CubicSite} (hj : 0 < lateral j) (a : ℝ) (m N : ℕ) (hn : 0 < N) (s : ℝ) :
    bodyMean (Passage.record hj a 0 m N hn) s = 2 * linkMean j a m N s := by
  simp only [bodyMean,Passage.record,Passage.runBody,Release.pairSet,linkMean,
    Matter.path,Matter.accel,Release.centerScale]
  rw [← mul_div_assoc,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem newtonSlope {j : CubicSite} (hj : 0 < lateral j) (a : ℝ) (m N : ℕ) (hn : 0 < N) :
    HasDerivAt (linkMean j a m N)
      ((Passage.track hj a 0 (m+N) - Passage.track hj a 0 m) / (N:ℝ) / 2) 0 := by
  obtain ⟨_,q,r⟩ := Passage.recordData hj a 0 m N hn
  have d := Joint.bodySlope (Passage.record hj a 0 m N hn) r q
  rw [Passage.window] at d
  have eq : linkMean j a m N =
      fun s => bodyMean (Passage.record hj a 0 m N hn) s / 2 := by
    funext s
    rw [chart]; ring
  rw [eq]
  exact d.div_const 2

variable (p : Sample)

def agg (g : Flyby.Bond) := ∑ i ∈ screen p.x, ∑ d, g i d

def coeff (z : ℤ → ℝ) : Flyby.Bond := fun i d =>
  project (route p) (fun t => if t ≤ depth i ∧ depth (nb i d) < t then
    z t / energy (route p) p.x.N t else 0)

theorem integral (z : ℤ → ℝ) (g : Flyby.Bond) :
    agg p (fun i d => coeff p z i d * g i d) =
      project (route p) (fun t =>
        z t * (Flyby.plane (screen p.x) t mass g / energy (route p) p.x.N t)) := by
  simp only [agg,coeff,PulseFlyby.project,Flyby.plane,mass,one_mul,Finset.sum_div,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro d _
  have move (P : Prop) [Decidable P] (z e x : ℝ) :
      (if P then z/e else 0) * x = z * ((if P then x else 0) / e) := by
    split <;> ring
  simp only [sub_mul,div_mul_eq_mul_div,move]

def lever : Flyby.Bond := fun i d =>
  coeff p (fun _ => 1) i d * ((p.x.b:ℝ) * Flyby.offset p.x.b i d)

def control := wave p.x.j 0

theorem opticalSum :
    agg p (fun i d => lever p i d * transfer (control p) (asymmetric p.x) p.x.N i d) =
      Passage.beam p := by
  let g : Flyby.Bond := fun i d => Flyby.offset p.x.b i d *
    transfer (control p) (asymmetric p.x) p.x.N i d
  have a : ∀ t, Flyby.plane (screen p.x) t mass g = moment (route p) p.x.N t := by
    intro t
    rw [PulseFlyby.nativeMoment]
    change _ = Flyby.plane (screen p.x) t (Flyby.offset p.x.b)
      (transfer (control p) (asymmetric p.x) p.x.N)
    simp [Flyby.plane,mass,g]
  have e := integral p (fun _ => 1) g
  simp only [a,one_mul] at e
  change _ = (p.x.b:ℝ) * project (route p)
    (fun t => moment (route p) p.x.N t / energy (route p) p.x.N t)
  rw [← e]
  simp only [lever,agg,g,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro d _
  ring

theorem forwardSum (z : ℤ → ℝ) :
    agg p (fun i d => coeff p z i d * Modes.accumulated (control p) p.x.N i d) =
      project (route p) z := by
  rw [integral]
  have e (t : ℤ) (h : onPath (route p) t) :
      Flyby.plane (screen p.x) t mass (Modes.accumulated (control p) p.x.N) /
        energy (route p) p.x.N t = 1 := by
    change Carrier.net (route p).run 0 p.x.N t mass / _ = 1
    rw [PulseFlyby.energyEq, div_self (PulseFlyby.sampleReady p t h).ne']
  simp only [PulseFlyby.project,e _ (.inl rfl),e _ (.inr (.inl rfl)),e _ (.inr (.inr (.inl rfl))),
    e _ (.inr (.inr (.inr rfl))),mul_one]

/-- The half is the derivative of a square. The dot products retain only
    the response along each control diagonal. -/
def subtract (a b : ℝ) (u v : Field) : Field := fun n i =>
  (a:ℂ)*v n i - (b:ℂ)/2*u n i

theorem diag (a b : ℝ) (u v : Field) (n : ℕ) (i j : CubicSite) :
    OpticalReflection.link u (subtract a b u v) n i j =
      a * OpticalReflection.link u v n i j -
      b * Modes.imbalance (u n i) (u (n+1) i) (u n j) (u (n+1) j) := by
  simp [OpticalReflection.link,subtract,dotR,Complex.mul_re,Complex.mul_im,
    Modes.imbalance,Complex.normSq_apply,div_eq_mul_inv]
  ring

theorem remove (a b : ℝ) (u v : Field) (N : ℕ) (i : CubicSite) (d : C19Neighbor) :
    transfer u (subtract a b u v) N i d =
      a * transfer u v N i d - b * Modes.accumulated u N i d := by
  simp only [OpticalReflection.transfer,Modes.accumulated,diag,Modes.squareCurrent,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

def corrected (z : ℤ → ℝ) (i : CubicSite) (d : C19Neighbor) :=
  subtract (lever p i d) (coeff p z i d) (control p) (asymmetric p.x)

def row (z : ℤ → ℝ) : Flyby.Bond := fun i d =>
  transfer (control p) (corrected p z i d) p.x.N i d

theorem combined (z : ℤ → ℝ) :
    agg p (row p z) = Passage.beam p - project (route p) z := by
  rw [← opticalSum,← forwardSum]
  simp only [agg,row,corrected,remove,Finset.sum_sub_distrib]


/-- Compress after signed cancellation. Even at zero illumination the
    projected cost is well defined, since the measured term must vanish. -/
def cost (x u : ℝ) := x^2/u

theorem compress {x u v : ℝ} (h : Estimate x u v) :
    Estimate x u (cost x u) ∧ cost x u ≤ v := by
  have a := h.product
  rcases h.left.eq_or_lt with e|e
  · subst u
    rw [zero_mul] at a
    have b : x = 0 := by nlinarith only [a]
    rw [b,cost,div_zero]
    exact ⟨Estimate.empty,h.right⟩
  have c : cost x u ≤ v := (div_le_iff₀ e).mpr (by rw [mul_comm];exact a)
  refine ⟨⟨e.le,div_nonneg (sq_nonneg _) e.le,?_⟩,c⟩
  intro z _
  apply le_of_mul_le_mul_right _ e
  rw [add_mul,cost,div_mul_cancel₀ _ e.ne']
  nlinarith only [sq_nonneg (z*u - |x|),sq_abs x]

/-- One group per detector site. Sum over both time diagonals, the full
    duration, all incident directions and all four cuts before squaring. -/
def signal (i : CubicSite) := ∑ d, OpticalReflection.energy (control p) p.x.N i d
def raw (z : ℤ → ℝ) (i : CubicSite) :=
  ∑ d, OpticalReflection.energy (corrected p z i d) p.x.N i d
def site (z : ℤ → ℝ) (i : CubicSite) := ∑ d, row p z i d

theorem group (z : ℤ → ℝ) (i : CubicSite) :
    Estimate (site p z i) (signal p i) (raw p z i) := by
  unfold site signal raw row
  apply Estimate.total
  intro d _
  unfold OpticalReflection.transfer OpticalReflection.energy
  apply Estimate.total
  intro n _
  exact ((OpticalReflection.linkBound _ _ n i (nb i d)).combine
    (OpticalReflection.linkBound _ _ (n+1) i (nb i d))).scale _

def fluxSize := ∑ i ∈ screen p.x, signal p i
def price (z : ℤ → ℝ) :=
  fluxSize p * ∑ i ∈ screen p.x, cost (site p z i) (signal p i)

theorem bound (z : ℤ → ℝ) :
    (Passage.beam p - project (route p) z)^2 ≤ price p z ∧
    price p z ≤ fluxSize p * ∑ i ∈ screen p.x, raw p z i := by
  have a := Estimate.total (s:=screen p.x) (fun i _ => (compress (group p z i)).1)
  rw [← combined]
  exact ⟨a.product,mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun i _ => (compress (group p z i)).2)) a.left⟩

def target (a : ℝ) (t : ℤ) :=
  if t = p.outgoing.hi then -(Flyby.separation p.outgoing.lo p.outgoing.hi)*a else 0

theorem targetEq (a : ℝ) : project (route p) (target p a) = a := by
  have h := p.outgoing.ordered
  have u := p.incoming.ordered
  have l := p.upstream
  have r := p.downstream
  have nz := (Joint.widthPos p.outgoing).ne'
  simp only [PulseFlyby.project,route]
  unfold target
  rw [ite_eq_right (show p.incoming.lo ≠ p.outgoing.hi by omega),
    ite_eq_right (show p.incoming.hi ≠ p.outgoing.hi by omega),ite_eq_right h.ne,
    ite_eq_left rfl,sub_zero,zero_div,sub_zero,zero_sub,neg_mul,neg_div,neg_neg,
    mul_div_cancel_left₀ _ nz]

theorem calibrated (n : ℕ) :
    agg p (row p (target p (Passage.timed p n))) =
      Passage.beam p - Passage.impulse p n / (p.p.count:ℝ) := by
  rw [combined,targetEq,Passage.impulseLaw]

/-- Exact native force form. Opposite directions and repeated crossings
    remain signed before the two contributions are compared. -/
theorem forceForm (z : ℤ → ℝ) (i : CubicSite) (d : C19Neighbor) :
    row p z i d =
      lever p i d * Accumulated.accumulated (control p) (PulseTail.force p.x) p.x.N i d -
      coeff p z i d * Modes.accumulated (control p) p.x.N i d := by
  rw [row,corrected,remove,← PulseTail.shared,← Accumulated.transpose]
  rfl

theorem tilt (z w : ℤ → ℝ) (a b m : ℝ)
    (u : ∀ t, t = p.incoming.lo ∨ t = p.incoming.hi → w t = a + m*t)
    (v : ∀ t, t = p.outgoing.lo ∨ t = p.outgoing.hi → w t = b + m*t) :
    agg p (row p (fun t => z t - w t)) = agg p (row p z) := by
  rw [combined,combined,PulseFlyby.projectSub,PulseFlyby.drift _ w a b m u v,sub_zero]

theorem signedInterval (z : ℤ → ℝ) :
    |Passage.beam p - project (route p) z| ≤ Real.sqrt (price p z) := by
  exact ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt (bound p z).1))

theorem inward (z : ℤ → ℝ) (a : 0 < project (route p) z)
    (v : price p z < (project (route p) z)^2) :
    0 < PulseFlyby.turn (route p) p.x.N := by
  have b := (bound p z).1.trans_lt v
  have c : 0 < Passage.beam p := by
    by_contra! m
    nlinarith only [b,mul_nonpos_of_nonpos_of_nonneg m a.le,sq_nonneg (Passage.beam p)]
  exact pos_of_mul_pos_right c (by exact_mod_cast p.positiveImpact.le : (0:ℝ) ≤ (p.x.b:ℝ))

section Limits
variable {ι : Type} {F : Filter ι} {q : ι → Sample} {n : ι → ℕ}
    (align : ∀ᶠ i in F, Ranging.Aligned (q i) (n i))
    (sm : ∀ᶠ i in F, Passage.Smooth (q i).p)
    {A : ℝ} (ha : 0 < A)
    (cal : Tendsto (fun i => Passage.timed (q i) (n i)) F (𝓝 A))

include align sm ha cal in
theorem closure (ω : ι → ℝ) {δ : ℝ}
    (h : Tendsto (fun i => agg (q i) (row (q i)
      (target (q i) (Passage.timed (q i) (n i))))) F (𝓝 δ)) :
    Tendsto (fun i => optical (q i) (ω i) / material (q i)) F (𝓝 (4 * (1 + δ/A))) := by
  have b := h.sub (cal.const_mul (δ/A))
  rw [div_mul_cancel₀ _ ha.ne',sub_self] at b
  apply Passage.coefficient q n align sm ω _ ha
    (by simpa only [Passage.impulseLaw] using cal)
  apply b.congr
  intro i
  simp only [combined,targetEq,← Passage.impulseLaw]
  ring

include align sm ha cal in
theorem four (ω : ι → ℝ) (z : ι → ℤ → ℝ)
    (matchZ : ∀ᶠ i in F, project (route (q i)) (z i) = Passage.timed (q i) (n i))
    (small : Tendsto (fun i => price (q i) (z i)) F (𝓝 0)) :
    Tendsto (fun i => optical (q i) (ω i) / material (q i)) F (𝓝 4) := by
  have a : Tendsto (fun i => Passage.beam (q i) - project (route (q i)) (z i)) F (𝓝 0) := by
    have t := small.sqrt
    rw [Real.sqrt_zero] at t
    apply squeeze_zero_norm _ t
    intro i
    rw [Real.norm_eq_abs]
    exact signedInterval _ _
  have j := closure align sm ha cal ω (δ:=0) (by
    apply a.congr'
    filter_upwards [matchZ] with i hi
    rw [combined,targetEq,hi])
  simpa using j
end Limits

section Clock
/-- A zero control velocity removes the derivative of the clock, but
    keeps its actual control value. Continuity suffices. -/
theorem zeroClock {f g : ℝ → ℝ} {d : ℝ} (h : HasDerivAt f d 0)
    (z : f 0 = 0) (t : ContinuousAt g 0) (q : 0 < g 0) :
    HasDerivAt (fun s => f s / g s) (d / g 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at h ⊢
  have a : Tendsto g (𝓝[≠] 0) (𝓝 (g 0)) := t.continuousWithinAt
  apply (h.div a q.ne').congr
  intro s
  simp only [Pi.div_apply,zero_add,z,zero_div,sub_zero,smul_eq_mul,mul_div_assoc]

variable {j : CubicSite} (hj : 0 < lateral j) (a : ℝ)

def position (j : CubicSite) (a s : ℝ) :=
  Matter.path (Matter.outward j) j Matter.inwardChart a 0 s
def step (j : CubicSite) (a : ℝ) (k : ℕ) (s : ℝ) :=
  position j a s (k+1) - position j a s k

include hj in
theorem rest (k : ℕ) :
    step j a k 0 = 0 ∧ HasDerivAt (step j a k)
      (Matter.H / 2 * PairReflection.stationary j a k) 0 := by
  let v := Passage.record hj a 0 0 1 (by decide)
  have e : step j a k =ᶠ[𝓝 0] fun s => Matter.H / 2 * Passage.current v k s := by
    filter_upwards [v.valid] with s b
    have t := Matter.bodyVelocity b.1 (n:=k) (Finset.Subset.refl _) Release.axis
    rw [Release.centerScale,Release.centerScale] at t
    change 2 * position j a s (k+1) - 2 * position j a s k =
      (1/19)*Matter.drift (reach v.patch (k+1)) v.chart (v.body s (k+1)) / totalCharge v s at t
    unfold step
    rw [Passage.current,Matter.H]
    linear_combination t / 2
  constructor
  · rw [e.self_of_nhds]
    have z : Matter.drift (reach v.patch (k+1)) v.chart (v.body 0 (k+1)) = 0 :=
      PairReflection.restZero j a k
    change Matter.H / 2 * Passage.current v k 0 = 0
    rw [Passage.current,z,mul_zero,zero_div,mul_zero]
  · have b : HasDerivAt (Passage.current v k) (Passage.track hj a 0 k) 0 :=
      ((Passage.recordData hj a 0 0 1 (by decide)).1 k).hasDerivAt
    rw [PairReflection.releaseExact] at b
    exact (b.const_mul _).congr_of_eventuallyEq e

/-- Time arguments are the two endpoint tick lengths and the duration
    between the two velocity readings, all in the same measured units. -/
def measured (j : CubicSite) (a : ℝ) (m N : ℕ) (u v T : ℝ → ℝ) (s : ℝ) :=
  (step j a (m+N) s / v s - step j a m s / u s) / T s

include hj in
theorem clockSlope (m N : ℕ) {u v T : ℝ → ℝ}
    (cu : ContinuousAt u 0) (cv : ContinuousAt v 0) (ct : ContinuousAt T 0)
    (pu : 0 < u 0) (pv : 0 < v 0) (pt : 0 < T 0) :
    HasDerivAt (measured j a m N u v T)
      ((Matter.H/2 * PairReflection.stationary j a (m+N) / v 0 -
        Matter.H/2 * PairReflection.stationary j a m / u 0) / T 0) 0 := by
  obtain ⟨z,d⟩ := rest hj a m
  obtain ⟨w,e⟩ := rest hj a (m+N)
  exact zeroClock ((zeroClock e w cv pv).fun_sub (zeroClock d z cu pu))
    (by simp only [z,w,zero_div,sub_zero]) ct pt

include hj in
theorem clockUnits (m N : ℕ) (hn : 0 < N) {u v T : ℝ → ℝ}
    (cu : ContinuousAt u 0) (cv : ContinuousAt v 0) (ct : ContinuousAt T 0)
    (pu : u 0 = 1/19) (pv : v 0 = 1/19) (pt : T 0 = (N:ℝ)/19) :
    2 * deriv (measured j a m N u v T) 0 =
      bodyRate (Passage.record hj a 0 m N hn) := by
  rw [(clockSlope hj a m N cu cv ct (by rw [pu];norm_num)
    (by rw [pv];norm_num) (by rw [pt];positivity)).deriv,pu,pv,pt,
    PairReflection.releaseSlope,Matter.H]
  ring
end Clock

/-- Reuse the Newton chart without assuming clock agreement at later
    times. The absolute control times must be calibrated separately. -/
theorem newtonTarget {j : CubicSite} (hj : 0 < lateral j) (a : ℝ) (m N : ℕ) (hn : 0 < N)
    (same : p.p = Passage.record hj a 0 m N hn) (n : ℕ) :
    Passage.timed p n =
      ((lateral j:ℝ)+1)^2 * (2 * deriv (linkMean j a m N) 0) *
        (Receiver.legTime 76 n / Ranging.rate)^2 := by
  rw [Passage.timed,Passage.pull,same,PairReflection.fixedCenter,(newtonSlope hj a m N hn).deriv]
  change _ * ((Passage.track hj a 0 (m+N) - Passage.track hj a 0 m) / (N:ℝ)) * _ = _
  ring

theorem errorRatio {n : ℕ} (h : Ranging.Aligned p n) (s : Passage.Smooth p.p)
    (a : 0 < Passage.timed p n) (ω : ℝ) (z : ℤ → ℝ)
    (e : project (route p) z = Passage.timed p n) :
    |optical p ω / material p - 4| ≤ 4 * Real.sqrt (price p z) / Passage.timed p n := by
  have b := signedInterval p z
  rw [e] at b
  have nz : Release.conversion n ≠ 0 := by
    intro zero
    have t := Passage.units p h
    rw [zero,zero_mul] at t
    exact (by positivity : (0:ℝ) < 1 / Real.sqrt 2).ne t
  have u : optical p ω / material p - 4 =
      4 * (Passage.beam p - Passage.timed p n) / Passage.timed p n := by
    rw [← mul_div_mul_left _ _ nz, Passage.opticalLaw p h, Passage.matterLaw p h s]
    have t := a.ne'
    have v : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
  rw [u,abs_div,abs_mul,abs_of_pos a,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left b (by norm_num)) a.le

section FromRest
variable {j : CubicSite} (hj : 0 < lateral j) (a : ℝ)
include hj

theorem stationaryZero : PairReflection.stationary j a 0 = 0 := by
  obtain ⟨e,u⟩ := Matter.radialLink j
  obtain ⟨l,r,_⟩ := Matter.nearer hj
  have c : step j a 0 =ᶠ[𝓝 0] fun _ => (0:ℝ) := by
    filter_upwards [Matter.dynamics e l r u a 0] with s h
    exact sub_eq_zero.mpr h.1
  have h := (rest hj a 0).2.unique ((hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq c)
  exact (mul_eq_zero.mp h).resolve_left (by norm_num [Matter.H])

/-- The sign of the first-order average acceleration from rest is
    independent of the three positive clock calibrations. -/
theorem signFromRest (N : ℕ) {u v T : ℝ → ℝ}
    (cu : ContinuousAt u 0) (cv : ContinuousAt v 0) (ct : ContinuousAt T 0)
    (pu : 0 < u 0) (pv : 0 < v 0) (pt : 0 < T 0) :
    0 < deriv (measured j a 0 N u v T) 0 ↔ 0 < PairReflection.stationary j a N := by
  rw [(clockSlope hj a 0 N cu cv ct pu pv pt).deriv,stationaryZero hj,Nat.zero_add,
    mul_zero,zero_div,sub_zero,lt_div_iff₀ pt,zero_mul,lt_div_iff₀ pv,zero_mul]
  exact mul_pos_iff_of_pos_left (by norm_num [Matter.H])

/-- After a transient retain both responses. A net change in position
    alone gives neither endpoint of this expression. -/
theorem endpointTarget (m N : ℕ) (hn : 0 < N)
    (same : p.p = Passage.record hj a 0 m N hn) (n : ℕ) :
    Passage.timed p n = ((lateral j:ℝ)+1)^2 *
      ((PairReflection.stationary j a (m+N) - PairReflection.stationary j a m) / (N:ℝ)) *
        (Receiver.legTime 76 n / Ranging.rate)^2 := by
  rw [newtonTarget p hj a m N hn same n,(newtonSlope hj a m N hn).deriv,
    PairReflection.releaseExact,PairReflection.releaseExact]
  ring
end FromRest

end LightDeflection.PulseBalance
