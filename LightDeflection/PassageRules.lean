import LightDeflection.ReleaseScale
noncomputable section
namespace LightDeflection.Passage
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Matter
open LightDeflection.Joint LightDeflection.Ranging LightDeflection.Receiver
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1600000


/- Keep both initial layers of the same nonlinear experiment, including a push. -/
variable {j : CubicSite} (hj : 0 < lateral j) (a v : ℝ)

def runBody (j : CubicSite) (a v s : ℝ) :=
  launchPair (Release.pairSet j) (driveAt j v) a s

def record (hj : 0 < lateral j) (a v : ℝ) (m N : ℕ) (hn : 0 < N) : Probe where
  body := runBody j a v
  patch := Release.pairSet j
  chart := Release.axis
  start := m
  count := N
  duration := hn
  valid := by
    obtain ⟨l,r,_⟩ := nearer hj
    filter_upwards [environment,chargePair (radialLink j).1 (driveAt j v) a,
      positiveDose l,positiveDose r] with s e q u w
    exact ⟨pairDressed _ _ _ e.1,q.symm ▸ show (dose (Matter.outward j) s + dose j s)/(1/19) ≠ 0 by
      positivity⟩

include hj in
theorem initialRegular : regular (fun s => runBody j a v s 0) := by
  obtain ⟨l,r,_⟩ := nearer hj
  have off (i) (h : i ∈ Release.pairSet j) : i ≠ 0 := by
    simp only [Release.pairSet,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with e | e <;> rw [e] <;> assumption
  have z (i) (h : i ≠ 0) : DifferentiableAt ℝ (supplement i) 0 := by
    have dr : DifferentiableAt ℝ (fun s => rad s i) 0 := by unfold rad radius; fun_prop
    have t : 0 < LeanMetric.alpha.im := LeanMetric.reference_rotors.2.2.2.1
    have b : 0 < rad 0 i := by norm_num [rad,radius]
    exact (loadContinuous _ h).2.div (dr.mul_const _) (by positivity)
  have u (i) (h : i ≠ 0) : DifferentiableAt ℝ (fun s => offsetP i s (driveAt j v i)) 0 := by
    have dp := (pitchSlope i h).differentiableAt
    have py := (orbitSmooth 1).2 i 2
    have du := (loadContinuous _ h).1.sqrt (show pop 0 i ≠ 0 by
      rw [popZero]; exact background_interior.1.ne')
    unfold offsetP
    fun_prop
  change regular (priorPair (Release.pairSet j) (driveAt j v) a)
  constructor
  · intro i k
    by_cases h : i ∈ Release.pairSet j
    · have dc := (orbitSmooth 0).1 i 2
      have dz := z i (off i h)
      fin_cases k <;> simp [priorPair,h]; fun_prop
    · simp only [priorPair,h,ite_false]
      exact (orbitSmooth 0).1 i k
  · intro i k
    by_cases h : i ∈ Release.pairSet j
    · have dp := (orbitSmooth 0).2 i 2
      have du := u i (off i h)
      fin_cases k <;> simp [priorPair,h]; fun_prop
    · simp only [priorPair,h,ite_false]
      exact (orbitSmooth 0).2 i k

include hj in
theorem allRegular (k : ℕ) : regular (fun s => runBody j a v s k) := by
  induction k using Nat.twoStepInduction with
  | zero => exact initialRegular hj a v
  | one => exact orbitSmooth 1
  | more k u w => exact nextSmooth (x:=fun s => runBody j a v s k) (y:=fun s => runBody j a v s (k+1)) u w

/-- Charge-normalized phase drift divided by the native time step.
This is evaluated on the full domain of dependence, with no moving cutoff. -/
def current (p : Probe) (k : ℕ) (s : ℝ) :=
  19 * Matter.drift (reach p.patch (k+1)) p.chart (p.body s (k+1)) / totalCharge p s

def response (p : Probe) (k : ℕ) := deriv (current p k) 0

theorem endsLaw (p : Probe) :
    ends p =ᶠ[𝓝 0] fun s =>
      (current p (p.start+p.count) s - current p p.start s) / (p.count:ℝ) := by
  filter_upwards [p.valid] with s b
  have t (k : ℕ) : motionStep p.patch p.chart (p.body s) (history s) k =
      Matter.H * current p k s := by
    rw [probeStep b.1,bodyVelocity b.1 (Finset.Subset.refl _),current,totalCharge,Matter.H]
    ring
  rw [ends,endpointChange,t,t,Matter.H]
  ring

def Smooth (p : Probe) := ∀ k, DifferentiableAt ℝ (current p k) 0

theorem smoothRule (p : Probe) (r : ∀ k, regular (fun s => p.body s k))
    (q : DifferentiableAt ℝ (totalCharge p) 0) : Smooth p := by
  intro k
  apply DifferentiableAt.div _ q p.valid.self_of_nhds.2
  apply DifferentiableAt.const_mul
  unfold Matter.drift
  apply DifferentiableAt.fun_sum
  intro i _
  apply DifferentiableAt.fun_sum
  intro d _
  apply DifferentiableAt.const_mul
  simp only [flowArea]
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.fun_sum
  intro w _
  have u := areaSmooth (r (k+1)) i w
  have y := areaSmooth (r (k+1)) (nb i d) w
  simp only [Complex.star_def,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  fun_prop

theorem bodyData (p : Probe) (h : Smooth p) (q : DifferentiableAt ℝ (totalCharge p) 0) :
    DifferentiableAt ℝ (change p) 0 ∧
    bodyRate p = (response p (p.start+p.count) - response p p.start) / (p.count:ℝ) := by
  have d : HasDerivAt (ends p)
      ((response p (p.start+p.count) - response p p.start) / (p.count:ℝ)) 0 :=
    (((h _).hasDerivAt.sub (h _).hasDerivAt).div_const _).congr_of_eventuallyEq (endsLaw p)
  have y : DifferentiableAt ℝ (change p) 0 := q.mul d.differentiableAt
  exact ⟨y,(bodySlope p y q).unique (d.congr_of_eventuallyEq (matchMean p))⟩

theorem recordData (m N : ℕ) (hn : 0 < N) :
    let p := record hj a v m N hn
    Smooth p ∧ DifferentiableAt ℝ (totalCharge p) 0 ∧ DifferentiableAt ℝ (change p) 0 := by
  intro p
  obtain ⟨l,r,_⟩ := nearer hj
  have q : DifferentiableAt ℝ (totalCharge p) 0 :=
    (((loadContinuous _ l).2.add (loadContinuous _ r).2).div_const (1/19)).congr_of_eventuallyEq
      (chargePair (radialLink j).1 (driveAt j v) a)
  have d := smoothRule p (allRegular hj a v) q
  exact ⟨d,q,(bodyData p d q).1⟩

/-- The first kick is only one term in the mean of the same history.
Everything after it includes all seven pairs. -/
def track (hj : 0 < lateral j) (a v : ℝ) (k : ℕ) :=
  response (record hj a v 0 1 (by decide)) k

theorem window (m N : ℕ) (hn : 0 < N) :
    bodyRate (record hj a v m N hn) =
    (track hj a v (m+N) - track hj a v m) / N := by
  obtain ⟨z,q,_⟩ := recordData hj a v m N hn
  exact (bodyData _ z q).2

theorem afterFirst (N : ℕ) :
    bodyRate (record hj a 0 0 (N+1) (Nat.succ_pos _)) =
    Release.response j a / ((N:ℝ)+1) +
      (track hj a 0 (N+1) - track hj a 0 1) / ((N:ℝ)+1) := by
  have w := window hj a 0 0 1 (by decide)
  change bodyRate (Release.probe hj a) = _ at w
  rw [Release.rateLaw,Nat.cast_one,div_one] at w
  rw [window,w,Nat.zero_add,Nat.cast_add,Nat.cast_one]
  ring

/-- Refinement of the previous radial integral with a growing time window.
A bounded first kick alone cannot sustain the measured mean. -/
theorem firstFades {T : ℝ} (ht : 0 < T)
    (time : Tendsto (fun k => legTime 76 k) atTop (𝓝 T)) {N M : ℕ → ℕ}
    (far : Tendsto N atTop atTop) (long : Tendsto M atTop atTop) :
    Tendsto (fun k => Release.integratedMass a k (N k) (Release.conversion k) /
      (M k : ℝ)) atTop (𝓝 0) :=
  (Release.scaleLimit a ht time far).div_atTop (tendsto_natCast_atTop_atTop.comp long)

/-- The signed energy crossing the entire plane in one update.
The support is allowed to grow with time. -/
def crossing (r : Run) (t : ℤ) (w : Flyby.Bond) (k : ℕ) (s : ℝ) :=
  plane (reach r.A (k+1+1)) t w (Carrier.flow (lit r s) k)

theorem crossingSmooth (r : Run) (t : ℤ) (w : Flyby.Bond) (k : ℕ) :
    DifferentiableAt ℝ (crossing r t w k) 0 := by
  unfold crossing plane
  apply DifferentiableAt.fun_sum
  intro i _
  apply DifferentiableAt.fun_sum
  intro d _
  by_cases h : t ≤ depth i ∧ depth (nb i d) < t
  · simp only [h]
    exact (Carrier.smoothFlow r k i d).const_mul _
  · simp only [h,ite_false]
    exact differentiableAt_const _

theorem netStep (r : Run) (t : ℤ) (w : Flyby.Bond) (k : ℕ) (s : ℝ) :
    Carrier.net r s (k+1) t w = Carrier.net r s k t w + crossing r t w k s := by
  have grow : Carrier.net r s k t w =
      plane (reach r.A (k+1+1)) t w (Carrier.across r s k) := by
    unfold Carrier.net plane
    apply Finset.sum_subset (reachMono r.A (Nat.le_succ _))
    intro i _ hi
    have h (d) : Carrier.across r s k i d = 0 :=
      Finset.sum_eq_zero fun n hn => Carrier.offFlow r s hi (Finset.mem_range.mp hn) d
    simp [h]
  rw [grow]
  simp only [Carrier.net,crossing,plane,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro d _
  simp only [Carrier.across,Finset.sum_range_succ,mul_add]
  split <;> simp

theorem netSum (r : Run) (t : ℤ) (w : Flyby.Bond) (N : ℕ) (s : ℝ) :
    Carrier.net r s N t w = ∑ k ∈ Finset.range N, crossing r t w k s := by
  induction N with
  | zero => simp [Carrier.net,plane,Carrier.across]
  | succ k ih => rw [netStep,ih,Finset.sum_range_succ]

/-- Late arrivals can change the center by changing either its signed moment
or the energy used as its denominator. -/
def power (r : Run) (t : ℤ) (k : ℕ) := crossing r t mass k 0
def turnKick (r : Run) (b t : ℤ) (k : ℕ) := deriv (crossing r t (Flyby.offset b) k) 0
def total (f : ℕ → ℝ) (N : ℕ) := ∑ k ∈ Finset.range N, f k
def reading (r : Run) (b t : ℤ) (N : ℕ) :=
  total (turnKick r b t) N / total (power r t) N

theorem exactReading (x : Joint.Shot) (ω : ℝ) (t : ℤ) :
    planeRate x ω t = reading x.j x.b t x.N := by
  have d := HasDerivAt.fun_sum (u:=Finset.range x.N)
    (fun k _ => (crossingSmooth x.j t (Flyby.offset x.b) k).hasDerivAt)
  have e : (fun s => plane (reach x.j.A (x.N+1)) t (Flyby.offset x.b)
      (linkRecord ω (lit x.j s) x.N)) =
      fun s => ∑ k ∈ Finset.range x.N, crossing x.j t (Flyby.offset x.b) k s := by
    funext s
    rw [← planeEq,netSum]
  rw [planeRate,e,d.deriv,netSum]
  rfl

/-- Extend the geometric leading-edge result to the energy current.
The quadratic boundary terms in Carrier.flux remain in this proof. -/
theorem edgeMoment (r : Run) (seed : r.A = tandem j) (k : ℕ) (t : ℤ)
    (early : depth j + 2*((k:ℤ)+2) ≤ t) (s : ℝ) :
    crossing r t (Flyby.offset (lateral j)) k s = 0 := by
  unfold crossing plane
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro d _
  split
  · next h =>
      rw [seed] at hi
      have u := narrow j hi
      have left := le_abs_self (lateral i - lateral j)
      have right := neg_le_abs (lateral i - lateral j)
      have l : lateral i = lateral j := by
        have := h.1
        omega
      by_cases v : nb i d ∈ reach r.A (k+1)
      · rw [seed] at v
        have z := narrow j v
        have p := (Dynamic.bounds d).1
        have q := stepDepth i d
        have left' := le_abs_self (lateral (nb i d) - lateral j)
        have right' := neg_le_abs (lateral (nb i d) - lateral j)
        have m : lateral (nb i d) = lateral j := by
          have := h.1
          omega
        simp [Flyby.offset,arm,l,m]
      · have off : i ∉ reach r.A (k+1) := by
          intro g
          rw [seed] at g
          have := narrow j g
          have deep := h.1
          omega
        have x := Carrier.silent r s off k (by omega)
        have y := Carrier.silent r s off (k+1) le_rfl
        have z := Carrier.silent r s v k (by omega)
        have w := Carrier.silent r s v (k+1) le_rfl
        simp [Carrier.flow,Carrier.flux,x.1,x.2,y.2,z.1,z.2,w.2,dotR]
  · rfl

theorem edgeKick (r : Run) (seed : r.A = tandem j) (k : ℕ) (t : ℤ)
    (early : depth j + 2*((k:ℤ)+2) ≤ t) : turnKick r (lateral j) t k = 0 := by
  rw [turnKick,funext (edgeMoment r seed k t early)]
  simp

/-- A signed correction for each new crossing relative to a fixed early
reading. The second term includes all returns and changes of weight. -/
def correction (r : Run) (b t : ℤ) (z : ℝ) (k : ℕ) :=
  turnKick r b t k - z * power r t k

theorem residual (r : Run) (b t : ℤ) (z : ℝ) (N : ℕ) :
    total (correction r b t z) N = total (turnKick r b t) N - z * total (power r t) N := by
  simp only [total,correction,Finset.sum_sub_distrib,Finset.mul_sum]

theorem lateShiftLaw (r : Run) (b t : ℤ) (m k : ℕ)
    (e : total (power r t) m ≠ 0) (f : total (power r t) (m+k) ≠ 0) :
    reading r b t (m+k) - reading r b t m =
      (∑ l ∈ Finset.range k, correction r b t (reading r b t m) (m+l)) /
        total (power r t) (m+k) := by
  have sub : ∀ g : ℕ → ℝ, ∑ l ∈ Finset.range k, g (m+l) = total g (m+k) - total g m := by
    intro g
    rw [total,Finset.sum_range_add,total,add_sub_cancel_left]
  rw [sub,residual,residual,reading,reading]
  field_simp
  ring

theorem limitReading (r : Run) (b t : ℤ) (z : ℝ) {P : ℝ} (p : 0 < P)
    (h : Tendsto (total (power r t)) atTop (𝓝 P)) :
    Tendsto (reading r b t) atTop (𝓝 z) ↔
      Tendsto (total (correction r b t z)) atTop (𝓝 0) := by
  constructor
  · intro u
    have l := (u.sub_const z).mul h
    rw [sub_self,zero_mul] at l
    apply l.congr'
    filter_upwards [h.eventually_ne p.ne'] with k hk
    rw [residual,reading,sub_mul,div_mul_cancel₀ _ hk]
  · intro u
    have l := (u.div h p.ne').add_const z
    rw [zero_div,zero_add] at l
    apply l.congr'
    filter_upwards [h.eventually_ne p.ne'] with k hk
    rw [Pi.div_apply,residual,reading,sub_div,mul_div_cancel_right₀ _ hk,sub_add_cancel]

/-- The four planes use their own full, signed control energy. -/
def spanTurn {x : Joint.Shot} (u : Span x) :=
  (reading x.j x.b u.hi x.N - reading x.j x.b u.lo x.N) / Flyby.separation u.lo u.hi

def beam (p : Sample) := (p.x.b:ℝ) * (spanTurn p.incoming - spanTurn p.outgoing)

def pull (p : Sample) :=
  Ranging.baseline p.p ^ 2 * ((response p.p (p.p.start+p.p.count) - response p.p p.p.start) /
    (p.p.count:ℝ))

def timed (p : Sample) (n : ℕ) := pull p * (legTime 76 n / rate)^2

variable {n : ℕ} (p : Sample) (h : Aligned p n) (smooth : Smooth p.p)

include h in
theorem units : Release.conversion n * unitLength n = 1 / Real.sqrt 2 := by
  have y := (rangePositive h.refined h.timePos).ne'
  rw [Release.conversion]
  field_simp

include h in
theorem opticalLaw (ω : ℝ) :
    Release.conversion n * optical p ω = (1 / Real.sqrt 2) * beam p := by
  rw [optical,h.impact,← mul_assoc,← mul_assoc,units p h]
  simp only [beam,spanTurn,lightRate,Joint.slopeAt,exactReading,mul_assoc]

include h smooth in
theorem matterLaw :
    Release.conversion n * material p = (1 / Real.sqrt 2) * (timed p n / 4) := by
  rw [material,reducedMass p n h,← mul_assoc,← mul_assoc,units p h,
    (bodyData p.p smooth p.smoothAmount).2,timed,pull]
  ring

/- With the inverse-mesh source convention, no residual factor of pitch
survives. The lag is still a measured quantity. -/
include h smooth in
theorem fullRule (c : ℝ) :
    Tendsto (combinedSlope p n c (Release.conversion n)) (𝓝[≠] 0)
      (𝓝 ((1 / Real.sqrt 2) * (beam p - c/4 * timed p n))) := by
  have t := nativeCombined p n h c (Release.conversion n) 0
  rw [mul_sub,mul_left_comm (Release.conversion n) c, opticalLaw p h,
    matterLaw p h smooth] at t
  convert t using 2
  ring

/-- A per-update signed acceleration response from the two adjacent
currents. It is essential to subtract the control before accumulating. -/
def kick (p : Probe) (k : ℕ) := response p (k+1) - response p k

theorem kickLaw (q : Probe) (z : Smooth q) (k : ℕ) :
    HasDerivAt (fun s => accel (Matter.center q.chart q.patch (q.body s) (history s)) k)
      (kick q k) 0 := by
  apply ((z (k+1)).hasDerivAt.sub (z k).hasDerivAt).congr_of_eventuallyEq
  filter_upwards [q.valid] with s b
  rw [Pi.sub_apply,accel,show ∀ x y z : ℝ, x - 2*y + z = (x-y)-(y-z) by intros; ring,
    bodyVelocity b.1 (Finset.Subset.refl _),bodyVelocity b.1 (Finset.Subset.refl _)]
  unfold current totalCharge Matter.H
  ring

theorem sumKicks (q : Probe) :
    ∑ k ∈ Finset.range q.count, kick q (q.start+k) =
      response q (q.start+q.count) - response q q.start := by
  simpa only [kick,Nat.add_assoc,Nat.add_zero] using
    Finset.sum_range_sub (fun k => response q (q.start+k)) q.count

/-- To supply a nonzero calibration, the weighted accumulated kicks must
grow with the count. A bounded accumulated impulse washes out. -/
def impulse (p : Sample) (n : ℕ) :=
  Ranging.baseline p.p ^ 2 * (legTime 76 n / rate)^2 *
    ∑ k ∈ Finset.range p.p.count, kick p.p (p.p.start+k)

theorem impulseLaw (p : Sample) (n : ℕ) : timed p n = impulse p n / p.p.count := by
  rw [timed,pull,impulse,sumKicks]
  ring

section Limits
variable {ι : Type} {F : Filter ι} (q : ι → Sample) (mesh : ι → ℕ)
    (align : ∀ᶠ i in F, Aligned (q i) (mesh i))
    (sm : ∀ᶠ i in F, Smooth (q i).p)

include align sm in
theorem calibration {A : ℝ}
    (u : Tendsto (fun i => impulse (q i) (mesh i) / (q i).p.count) F (𝓝 A)) :
    Tendsto (fun i => Release.conversion (mesh i) * material (q i)) F
      (𝓝 ((1 / Real.sqrt 2) * (A/4))) := by
  apply ((u.div_const 4).const_mul (1 / Real.sqrt 2)).congr'
  filter_upwards [align,sm] with i h r
  rw [matterLaw _ h r,impulseLaw]

include align sm in
theorem boundedImpulse {B : ℝ} (long : Tendsto (fun i => (q i).p.count) F atTop)
    (b : ∀ᶠ i in F, |impulse (q i) (mesh i)| ≤ B) :
    Tendsto (fun i => Release.conversion (mesh i) * material (q i)) F (𝓝 0) := by
  have d : Tendsto (fun i => ((q i).p.count:ℝ)) F atTop :=
    tendsto_natCast_atTop_atTop.comp long
  have u : Tendsto (fun i => impulse (q i) (mesh i) / (q i).p.count) F (𝓝 0) := by
    apply squeeze_zero_norm' _ ((tendsto_const_nhds (x:=B)).div_atTop d)
    filter_upwards [b] with i hi
    have c : |((q i).p.count:ℝ)| = ((q i).p.count:ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
    rw [Real.norm_eq_abs,abs_div,c]
    exact div_le_div_of_nonneg_right hi (Nat.cast_nonneg _)
  simpa only [zero_div,mul_zero] using calibration q mesh align sm u

include align sm in
theorem coefficient (ω : ι → ℝ) (c : ℝ) {A : ℝ} (pos : 0 < A)
    (u : Tendsto (fun i => impulse (q i) (mesh i) / (q i).p.count) F (𝓝 A))
    (balance : Tendsto (fun i => beam (q i) -
      c / 4 * (impulse (q i) (mesh i) / (q i).p.count)) F (𝓝 0)) :
    Tendsto (fun i => optical (q i) (ω i) / material (q i)) F (𝓝 c) := by
  apply Joint.ratioLimit q ω (fun i => Release.conversion (mesh i)) c
    (calibration q mesh align sm u) (by positivity)
  have t := balance.const_mul (1 / Real.sqrt 2)
  rw [mul_zero] at t
  apply t.congr'
  filter_upwards [align,sm] with i h r
  rw [Joint.discrepancy,(jointSlope (q i) (ω i) c).deriv,mul_sub (Release.conversion _),
    mul_left_comm (Release.conversion _) c,opticalLaw _ h,matterLaw _ h r,impulseLaw]
  ring

end Limits

end LightDeflection.Passage
