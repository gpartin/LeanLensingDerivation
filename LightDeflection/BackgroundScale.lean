import LightDeflection.SignedCoefficient
import LightDeflection.EmptyProfile
import LightDeflection.Point
noncomputable section
namespace LightDeflection.BackgroundScale
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic LightDeflection.Joint
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 900000

/-- The spatial entry of the local optical metric, in the radius clock.
    This is a local characteristic, not a pulse arrival time. -/
def rulerSq (q : Q) (i : CubicSite) :=
  LeanMetric.Interval.spatial (‖q.chi i 2‖^2/361) (‖q.psi i 2‖^2/361)

/-- At every site the point family is populated. Its transverse receiver
    reading is identically zero. Both clock and local ruler are stationary
    even for nonzero sufficiently weak sources. -/
theorem actual :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ i n,
      0 < density ((history s n).psi i) ∧
      Receiver.signalPower ((history s n).chi i) ((history s n).psi i) = 0 ∧
      V37CycleClockLoad.clock (history s n) i = V37CycleClockLoad.clock (history s 0) i ∧
      rulerSq (history s n) i = rulerSq (history s 0) i := by
  filter_upwards [point_histories,environment] with s p b
  intro i n
  have a := gravityAxial s n i
  refine ⟨(p.2 n).1 i,?_,((p.2 n).2.1 i).trans ((p.2 0).2.1 i).symm,?_⟩
  · simp [Receiver.signalPower,a.1,a.2.2.1]
  · unfold rulerSq
    rw [(b.2 n i).1,(b.2 n i).2,(b.2 0 i).1,(b.2 0 i).2]

/-- A common transverse chi field on the initial layers. No statistical
    distribution, radiation spectrum, or superposition principle is used. -/
def addField (q : Q) (u : CubicSite → ℂ) : Q :=
  ⟨q.psi,fun i => ![u i,0,q.chi i 2]⟩

def loaded (u v : CubicSite → ℂ) (s : ℝ) :=
  evolve (1/19) (addField (history s 0) u) (addField (history s 1) v)

theorem native (u v : CubicSite → ℂ) (s : ℝ) :
    Stage1.FreelyEvolves (1/19) (loaded u v s) := free _ _ _

def wellDiff (t r : ℝ) := (r^2+t-361)^5 - (r^2-361)^5

theorem force {q : Q} (i : CubicSite) (ax : axial q i) (v : CubicSite → ℂ) :
    let y := addField q v
    kickC (y.psi i) (y.chi i) (lap (W y) i) (lap y.chi i) 2 -
      kickC (q.psi i) (q.chi i) (lap (W q) i) (lap q.chi i) 2 =
      Complex.ofReal (-3 / (19:ℝ)^8 * wellDiff (Complex.normSq (v i)) ‖q.chi i 2‖) * q.chi i 2 := by
  intro y
  have d : density (y.chi i) = ‖q.chi i 2‖^2 + Complex.normSq (v i) := by
    simp [density,y,addField,Fin.sum_univ_three,Complex.normSq_eq_norm_sq,add_comm]
  have c : density (q.chi i) = ‖q.chi i 2‖^2 := by
    simp [density,Fin.sum_univ_three,ax.1,ax.2.1,Complex.normSq_eq_norm_sq]
  have l : lap y.chi i 2 = lap q.chi i 2 := rfl
  have p : y.psi = q.psi := rfl
  have z : y.chi i 2 = q.chi i 2 := rfl
  simp only [kickC,c3Add,c3ScaleReal,p,d,c,l,z]
  simp [adj,ax.2.2.1,ax.2.2.2,wellDiff]
  ring

/-- Project the change in the axial regulator onto the control phase, per
    unit local radius. All nonlinear terms in the first free update remain. -/
def shift (u v : CubicSite → ℂ) (i : CubicSite) (s : ℝ) :=
  (((loaded u v s 2).chi i 2 - (history s 2).chi i 2) / (history s 1).chi i 2).re

theorem shiftLaw (u v : CubicSite → ℂ) (i : CubicSite) :
    shift u v i =ᶠ[𝓝 0] (fun s => (-3 / (19:ℝ)^10) * wellDiff (Complex.normSq (v i)) (rad s i)) := by
  filter_upwards [environment] with s h
  have z : (history s 1).chi i 2 ≠ 0 := norm_pos_iff.mp (by linarith [(h.1.radius 1 i).1])
  have f := force i (gravityAxial s 1 i) v
  dsimp only at f
  rw [(h.2 1 i).1] at f
  have e : (loaded u v s 2).chi i 2 - (history s 2).chi i 2 =
      Complex.ofReal ((-3/(19:ℝ)^10)*wellDiff (Complex.normSq (v i)) (rad s i)) * (history s 1).chi i 2 := by
    rw [show history s 2 = _ from forced h.1.free 0]
    simp only [loaded,evolve,advance,advanceRow]
    have eq (q : Q) (w : CubicSite → ℂ) : (addField q w).chi i 2 = q.chi i 2 := rfl
    simp only [eq]
    unfold Wave.tick ApprovedLight.step
    push_cast at f ⊢
    linear_combination (1/361:ℂ) * f
  rw [shift,e,mul_div_cancel_right₀ _ z,Complex.ofReal_re]

/-- First variation of the matched regulator signal after removing its
    zero-source value. Even an identical initial loading can survive this
    subtraction through the nonlinear radial force. -/
theorem survives (u v : CubicSite → ℂ) (i : CubicSite)
    (on : 0 < Complex.normSq (v i)) (small : Complex.normSq (v i) ≤ 1) :
    deriv (fun s => shift u v i s - shift u v i 0) 0 < 0 := by
  let t := Complex.normSq (v i)
  have dr : HasDerivAt (fun s => rad s i) (-c19SliceKernel i) 0 := by
    simpa [rad,radius] using! (((hasDerivAt_id' (0:ℝ)).mul_const (c19SliceKernel i)).const_sub χref)
  have d := (((((dr.pow 2).add_const t).sub_const 361).pow 5).sub
    (((dr.pow 2).sub_const 361).pow 5)).const_mul (-3/(19:ℝ)^10)
  rw [deriv_sub_const, (d.congr_of_eventuallyEq (shiftLaw u v i)).deriv]
  have z : rad 0 i = χref := by simp [rad,radius]
  simp only [Pi.pow_apply,z]
  have a : 0 ≤ 361 - χref^2 - t := by
    change t ≤ 1 at small
    linarith
  have b := pow_lt_pow_left₀ (sub_lt_self (361 - χref^2) on) a (by decide : (4:ℕ) ≠ 0)
  have c : (χref^2+t-361)^4 < (χref^2-361)^4 := by
    rw [show χref^2+t-361 = -(361-χref^2-t) by ring,show χref^2-361 = -(361-χref^2) by ring]
    simpa only [Even.neg_pow (show Even (4:ℕ) from ⟨2,rfl⟩)] using b
  have r := EmptyFar.kernelPositive i
  have w := mul_pos (sub_pos.mpr c) r
  norm_num
  linarith only [w]

/-- A single change of length and time units at a common epoch. The
    measured speed must be expressed in the new units too. -/
theorem commonUnits (b turn r accel speed L T : ℝ) (hl : 0 < L) (ht : 0 < T) :
    (L*b*turn) / ((L*r)^2 * (L*accel/T^2) / (L*speed/T)^2) =
    (b*turn) / (r^2 * accel / speed^2) := by
  have e : (L*r)^2 * (L*accel/T^2) / (L*speed/T)^2 = L * (r^2 * accel / speed^2) := by
    by_cases z : speed = 0
    · simp [z]
    field_simp
  rw [e,mul_assoc,mul_div_mul_left _ _ hl.ne']

/-- Coeval isotropic readings of each direction. Allow each span to
    have its own scale. -/
def direction (x : Shot) (d : Span x) (L s : ℝ) :=
  Real.arctan ((L * centerAt x d.hi s - L * centerAt x d.lo s) /
    (L * Flyby.separation d.lo d.hi))

theorem coeval (x : Shot) (d : Span x) (L s : ℝ) (hl : 0 < L) :
    direction x d L s = directionAt x d s := by
  rw [direction,directionAt,← mul_sub,mul_div_mul_left _ _ hl.ne']

/-- Correcting for the same extra signal at the detector cancels only
    an additive contribution independent of source strength. -/
theorem matchedReadout (p : Sample) (ω b d : ℝ) :
    HasDerivAt (fun s => (lightSignal p s + b) - (lightSignal p 0 + b))
      (optical p ω) 0 ∧
    HasDerivAt (fun s => (matterSignal p s + d) - (matterSignal p 0 + d))
      (material p) 0 := by
  obtain ⟨l,m⟩ := signalSlopes p ω
  exact ⟨(l.add_const b).sub_const _,(m.add_const d).sub_const _⟩

/-- Positions relative to the release site, in the two-site Newton chart.
    L k is the length per label at observation k divided by the reference
    length. The clock and reference speed are held fixed here. -/
def displacement (j : CubicSite) (a : ℝ) (k : ℕ) (s : ℝ) :=
  PulseBalance.position j a s k - PulseBalance.position j a s 0

def velocity (j : CubicSite) (a : ℝ) (L : ℕ → ℝ) (k : ℕ) (s : ℝ) :=
  2 / Matter.H * (L (k+1) * displacement j a (k+1) s - L k * displacement j a k s)

def rateAt (j : CubicSite) (a : ℝ) (L : ℕ → ℝ) (k : ℕ) :=
  L (k+1) * PairReflection.stationary j a k +
    (L (k+1)-L k) * ∑ t ∈ Finset.range k, PairReflection.stationary j a t

variable {j : CubicSite} (hj : 0 < lateral j) (a : ℝ)

include hj in
theorem drift (k : ℕ) :
    HasDerivAt (displacement j a k)
      (Matter.H / 2 * ∑ t ∈ Finset.range k, PairReflection.stationary j a t) 0 := by
  have d := HasDerivAt.fun_sum (u:=Finset.range k)
    (fun t _ => (PulseBalance.rest hj a t).2)
  rw [← Finset.mul_sum] at d
  apply d.congr_of_eventuallyEq
  filter_upwards with s
  exact (Finset.sum_range_sub (PulseBalance.position j a s) k).symm

include hj in
theorem velocityLaw (L : ℕ → ℝ) (k : ℕ) :
    HasDerivAt (velocity j a L k) (rateAt j a L k) 0 := by
  have d := (((drift hj a (k+1)).const_mul (L (k+1))).fun_sub
    ((drift hj a k).const_mul (L k))).const_mul (2/Matter.H)
  rw [Finset.sum_range_succ] at d
  convert d using 1
  · rfl
  unfold rateAt Matter.H
  ring

def reading (j : CubicSite) (a : ℝ) (L : ℕ → ℝ) (m N : ℕ) (s : ℝ) :=
  (velocity j a L (m+N) s - velocity j a L m s) / N

def changeRate (j : CubicSite) (a : ℝ) (L : ℕ → ℝ) (k : ℕ) :=
  rateAt j a L k - PairReflection.stationary j a k

def correction (j : CubicSite) (a : ℝ) (L : ℕ → ℝ) (m N : ℕ) :=
  (changeRate j a L (m+N) - changeRate j a L m) / N

include hj in
theorem window (L : ℕ → ℝ) (m N : ℕ) (hn : 0 < N) :
    deriv (fun s => reading j a L m N s - reading j a L m N 0) 0 =
      bodyRate (Passage.record hj a 0 m N hn) + correction j a L m N := by
  have t := ((velocityLaw hj a L (m+N)).fun_sub (velocityLaw hj a L m)).div_const (N:ℝ)
  rw [deriv_sub_const,PairReflection.releaseSlope]
  change deriv (fun s => (velocity j a L (m+N) s - velocity j a L m s) / N) 0 = _
  rw [t.deriv,correction,changeRate,changeRate]
  ring

theorem fixed (m N : ℕ) :
    correction j a (fun _ => 1) m N = 0 := by simp [correction,changeRate,rateAt]

/- Even a shared time-dependent ruler can change the material measurement.
    This witness is a finite release, not a long-time calibration. -/
include hj in
theorem growth (L : ℕ → ℝ) (larger : 1 < L 2) (ha : a ≠ 0) :
    0 < correction j a L 0 1 := by
  have s := PairReflection.releaseSlope hj a 0 1 (by decide)
  rw [PushBalance.first,PushBalance.start,PulseBalance.stationaryZero hj] at s
  have t : 0 < PairReflection.stationary j a 1 := by
    simp at s
    rw [← s]
    exact Release.responsePos hj ha
  simp [correction,changeRate,rateAt,PulseBalance.stationaryZero hj]
  nlinarith [mul_pos (sub_pos.mpr larger) t]

/-- Scale a matched transverse disturbance. The stencil and the exterior
    area in the transverse kick are linear in this amplitude on layer one.
    The radial well is not. -/
def twiceField (v : CubicSite → ℂ) : CubicSite → ℂ := fun i => 2 * v i

theorem transverse (q : Q) (ax : ∀ i, axial q i) (v : CubicSite → ℂ) (i : CubicSite) :
    let y := addField q v
    let z := addField q (twiceField v)
    kickC (z.psi i) (z.chi i) (lap (W z) i) (lap z.chi i) 0 -
      2 * kickC (y.psi i) (y.chi i) (lap (W y) i) (lap y.chi i) 0 =
      Complex.ofReal (-6/(19:ℝ)^8 *
        ((‖q.chi i 2‖^2+4*Complex.normSq (v i)-361)^5 -
         (‖q.chi i 2‖^2+Complex.normSq (v i)-361)^5)) * v i := by
  intro y z
  have scaled {f g : CubicSite → C3} (k : Fin 3) (h : ∀ l, f l k = 2*g l k) :
      lap f i k = 2*lap g i k := by
    simp only [lap,scalarC19Laplacian,h,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    ring
  have w : lap (W z) i 1 = 2*lap (W y) i 1 := by
    apply scaled
    intro l
    simp [W,wedge,y,z,addField,twiceField,(ax l).2.2.1]
    ring
  have l : lap z.chi i 0 = 2*lap y.chi i 0 := scaled 0 (fun _ => rfl)
  have d : density (y.chi i) = ‖q.chi i 2‖^2 + Complex.normSq (v i) := by
    simp [density,y,addField,Fin.sum_univ_three,Complex.normSq_eq_norm_sq,add_comm]
  have c : density (z.chi i) = ‖q.chi i 2‖^2 + 4*Complex.normSq (v i) := by
    simp [density,z,addField,Fin.sum_univ_three,twiceField,Complex.normSq_eq_norm_sq]
    ring
  have p : y.psi = q.psi := rfl
  have r : z.psi = q.psi := rfl
  have h : z.chi i 0 = 2*v i := rfl
  have g : y.chi i 0 = v i := rfl
  simp only [kickC,c3Add,c3ScaleReal,p,r,d,c,l,h,g]
  simp [adj,(ax i).2.2.2,w]
  ring

/-- Extra transverse output with an identical coherent background:
    (pulse plus background minus background) minus (pulse minus blank).
    The blank has zero transverse component. -/
def extra (u v : CubicSite → ℂ) (i : CubicSite) (s : ℝ) :=
  (loaded (twiceField u) (twiceField v) s 2).chi i 0 - 2*(loaded u v s 2).chi i 0

theorem extraLaw (u v : CubicSite → ℂ) (i : CubicSite) :
    extra u v i =ᶠ[𝓝 0] fun s =>
      Complex.ofReal (-6/(19:ℝ)^10 *
        (((rad s i)^2+4*Complex.normSq (v i)-361)^5 -
         ((rad s i)^2+Complex.normSq (v i)-361)^5)) * v i := by
  filter_upwards [environment] with s h
  have f := transverse (history s 1) (gravityAxial s 1) v i
  dsimp only at f
  rw [(h.2 1 i).1] at f
  simp only [extra,loaded,evolve,advance,advanceRow]
  have eq (q : Q) (w : CubicSite → ℂ) : (addField q w).chi i 0 = w i := rfl
  simp only [eq]
  rw [show twiceField v i = 2*v i from rfl,show twiceField u i = 2*u i from rfl]
  push_cast at f ⊢
  linear_combination (1/361:ℂ) * f

theorem mixedWave (u v : CubicSite → ℂ) (i : CubicSite)
    (on : 0 < Complex.normSq (v i)) (small : Complex.normSq (v i) ≤ 1) :
    deriv (fun s => extra u v i s - extra u v i 0) 0 ≠ 0 := by
  let t := Complex.normSq (v i)
  have dr : HasDerivAt (fun s => rad s i) (-c19SliceKernel i) 0 := by
    simpa [rad,radius] using! (((hasDerivAt_id' (0:ℝ)).mul_const (c19SliceKernel i)).const_sub χref)
  have d := (((((dr.pow 2).add_const (4*t)).sub_const 361).pow 5).sub
    ((((dr.pow 2).add_const t).sub_const 361).pow 5)).const_mul (-6/(19:ℝ)^10)
  rw [deriv_sub_const, ((d.ofReal_comp.mul_const (v i)).congr_of_eventuallyEq (extraLaw u v i)).deriv]
  have z : rad 0 i = χref := by simp [rad,radius]
  simp only [Pi.pow_apply,z]
  apply mul_ne_zero _ (by intro he; simp [he] at on)
  apply Complex.ofReal_ne_zero.mpr
  have a : 0 ≤ 361 - χref^2 - 4*t := by
    change t ≤ 1 at small
    linarith
  have b := pow_lt_pow_left₀ (show 361-χref^2-4*t < 361-χref^2-t by
    change 0 < t at on; linarith) a (by decide : (4:ℕ) ≠ 0)
  have c : (χref^2+4*t-361)^4 < (χref^2+t-361)^4 := by
    rw [show χref^2+4*t-361 = -(361-χref^2-4*t) by ring,
        show χref^2+t-361 = -(361-χref^2-t) by ring]
    simpa only [Even.neg_pow (show Even (4:ℕ) from ⟨2,rfl⟩)] using b
  have w := mul_pos (sub_pos.mpr c) (EmptyFar.kernelPositive i)
  apply ne_of_lt
  norm_num
  linarith only [w]

/-- Relative scale of the local metric at one site. This compares
    epochs at a fixed site, not different sites along a ray. -/
def scale (s : ℝ) (i : CubicSite) (n : ℕ) :=
  Real.sqrt (rulerSq (history s n) i) / Real.sqrt (rulerSq (history s 0) i)

theorem scaleFixed :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ i, scale s i = fun _ => 1 := by
  filter_upwards [actual,environment] with s r e
  intro i
  have c : 0 < ‖(history s 0).chi i 2‖ := by linarith [(e.1.radius 0 i).1]
  have p := norm_pos_iff.mpr (e.1.present 0 i)
  have pos : 0 < rulerSq (history s 0) i :=
    (LeanMetric.Interval.local_metric (by positivity) (by positivity)).1
  funext n
  rw [scale,(r i n).2.2.2,div_self (Real.sqrt_pos.mpr pos).ne']

/-- Reread both directions and the relative material trajectory in the
    time-varying scale. Impact and mass conversion use the reference epoch.
    Each angular span is in a single frame. -/
def ratio (p : Sample) (j : CubicSite) (a : ℝ) (m N : ℕ)
    (L : ℝ → ℕ → ℝ) (u v : ℕ) :=
  let angle := fun s => direction p.x p.incoming (L s u) s -
    direction p.x p.outgoing (L s v) s
  let motion := fun s => reading j a (L s) m N s
  (p.impact * deriv (fun s => angle s - angle 0) 0) /
    (p.massScale * deriv (fun s => motion s - motion 0) 0)

include hj in
theorem ratioLaw (p : Sample) (m N : ℕ) (hn : 0 < N)
    (same : p.p = Passage.record hj a 0 m N hn) (ω : ℝ)
    (L : ℕ → ℝ) (pos : ∀ k, 0 < L k) (u v : ℕ) :
    ratio p j a m N (fun _ => L) u v =
      optical p ω / (material p + p.massScale * correction j a L m N) := by
  have e (s : ℝ) : direction p.x p.incoming (L u) s -
      direction p.x p.outgoing (L v) s =
      directionAt p.x p.incoming s - directionAt p.x p.outgoing s := by
    rw [coeval _ _ _ _ (pos u),coeval _ _ _ _ (pos v)]
  unfold ratio
  dsimp only
  simp_rw [e]
  change p.impact * deriv (inward p.x p.incoming p.outgoing) 0 / _ = _
  rw [(lightSlope p.x ω p.incoming p.outgoing).deriv,window hj a L m N hn,
    optical,material,same,mul_add]

include hj in
theorem noExpansionBias (p : Sample) (m N : ℕ) (hn : 0 < N)
    (same : p.p = Passage.record hj a 0 m N hn) (ω : ℝ)
    (i : CubicSite) (u v : ℕ) :
    ratio p j a m N (fun s => scale s i) u v = optical p ω / material p := by
  have eq : ratio p j a m N (fun s => scale s i) u v =
      ratio p j a m N (fun _ _ => 1) u v := by
    unfold ratio
    dsimp only
    congr 2
    · apply Filter.EventuallyEq.deriv_eq
      filter_upwards [scaleFixed] with s hs
      rw [hs i,scaleFixed.self_of_nhds i]
    · apply Filter.EventuallyEq.deriv_eq
      filter_upwards [scaleFixed] with s hs
      rw [hs i,scaleFixed.self_of_nhds i]
  rw [eq,ratioLaw hj a p m N hn same ω _ (fun _ => one_pos) u v,
    fixed,mul_zero,add_zero]

section Limits
variable {ι : Type} {F : Filter ι}

/-- dL and dK are changes in the physical weak responses, including
    their physical distance weights. They are not raw field changes.
    The denominator must remain positive in the limit. -/
theorem unchanged {L K dL dK : ι → ℝ} {k k' c : ℝ}
    (base : Tendsto (fun i => L i / K i) F (𝓝 c))
    (old : Tendsto K F (𝓝 k)) (hp : 0 < k)
    (now : Tendsto (fun i => K i + dK i) F (𝓝 k')) (hn : 0 < k') :
    Tendsto (fun i => (L i + dL i) / (K i + dK i)) F (𝓝 c) ↔
      Tendsto (fun i => dL i - c*dK i) F (𝓝 0) := by
  have t : Tendsto (fun i => L i - c*K i) F (𝓝 0) := by
    have u := (base.mul old).sub (old.const_mul c)
    rw [sub_self] at u
    apply u.congr'
    filter_upwards [old.eventually_ne hp.ne'] with i hi
    rw [div_mul_cancel₀ _ hi]
  constructor
  · intro h
    have u := ((h.mul now).sub (now.const_mul c)).sub t
    rw [sub_self,sub_zero] at u
    apply u.congr'
    filter_upwards [now.eventually_ne hn.ne'] with i hi
    rw [div_mul_cancel₀ _ hi]
    ring
  · intro h
    have u := ((t.add h).div now hn.ne').add_const c
    rw [zero_add,zero_div,zero_add] at u
    apply u.congr'
    filter_upwards [now.eventually_ne hn.ne'] with i hi
    simp only [Pi.div_apply]
    field_simp
    ring

end Limits

/-- Reverse the sign of the prepared wave on both initial layers.
    The first transverse update reverses exactly, for any phase profile. -/
theorem reverse (u v : CubicSite → ℂ) (i : CubicSite) (s : ℝ) :
    (loaded (-u) (-v) s 2).chi i 0 = -(loaded u v s 2).chi i 0 := by
  let q := history s 1
  let y := addField q v
  let z := addField q (-v)
  have linear {f g : CubicSite → C3} (k : Fin 3) (h : ∀ l, f l k = -g l k) :
      lap f i k = -lap g i k := by
    simp only [lap,scalarC19Laplacian,h,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro d _
    ring
  have w : lap (W z) i 1 = -lap (W y) i 1 := by
    apply linear
    intro l
    have a : axial q l := gravityAxial s 1 l
    simp [W,wedge,y,z,addField,a.2.2.1]
  have l : lap z.chi i 0 = -lap y.chi i 0 := linear 0 (fun _ => rfl)
  have d : density (z.chi i) = density (y.chi i) := by
    simp [density,y,z,addField,Fin.sum_univ_three]
  have a : axial q i := gravityAxial s 1 i
  have eq : kickC (z.psi i) (z.chi i) (lap (W z) i) (lap z.chi i) 0 =
      -kickC (y.psi i) (y.chi i) (lap (W y) i) (lap y.chi i) 0 := by
    have p : y.psi = q.psi := rfl
    have r : z.psi = q.psi := rfl
    have h : z.chi i 0 = -y.chi i 0 := rfl
    simp only [kickC,c3Add,c3ScaleReal,p,r,d,l,h]
    simp [adj,a.2.2.2,w]
    ring
  change 2*(-v i)-(-u i)+((1/19:ℝ):ℂ)^2 *
      kickC (z.psi i) (z.chi i) (lap (W z) i) (lap z.chi i) 0 =
    -(2*v i-u i+((1/19:ℝ):ℂ)^2 *
      kickC (y.psi i) (y.chi i) (lap (W y) i) (lap y.chi i) 0)
  rw [eq]
  ring

/-- A two-point, zero-mean background. In each trial subtract the
    background-only output before averaging the two signed amplitudes. -/
def balanced (u v : CubicSite → ℂ) (i : CubicSite) (s : ℝ) :=
  let out := fun x y => (loaded x y s 2).chi i 0
  ((out (u+u) (v+v) - out u v) + (out (u + -u) (v + -v) - out (-u) (-v))) / 2 -
    (out u v - out 0 0)

theorem zeroMean (u v : CubicSite → ℂ) (i : CubicSite)
    (on : 0 < Complex.normSq (v i)) (small : Complex.normSq (v i) ≤ 1) :
    deriv (fun s => balanced u v i s - balanced u v i 0) 0 ≠ 0 := by
  have eq (s : ℝ) : balanced u v i s = extra u v i s / 2 := by
    have z := reverse 0 0 i s
    rw [neg_zero] at z
    have plus (x : CubicSite → ℂ) : x+x = twiceField x := by
      funext y
      simp [twiceField,two_mul]
    simp only [balanced,add_neg_cancel,plus,reverse u v,extra]
    linear_combination (3/4:ℂ) * z
  simp only [eq,← sub_div,deriv_div_const]
  exact div_ne_zero (mixedWave u v i on small) (by norm_num)

/-- At fixed reference epoch, an arbitrary sequence of homogeneous rulers
    affects a nonzero limiting ratio exactly through the weighted endpoint
    term. The laws of motion and of the clock are held fixed in this test. -/
theorem rulerLimit {ι : Type} {F : Filter ι} (p : ι → Sample) (l : ι → CubicSite)
    (a : ℝ) (m N : ι → ℕ) (ω : ι → ℝ) (u v : ι → ℕ)
    (side : ∀ i, 0 < lateral (l i)) (long : ∀ i, 0 < N i)
    (same : ∀ i, (p i).p = Passage.record (side i) a 0 (m i) (N i) (long i))
    (L : ι → ℕ → ℝ) (pos : ∀ i k, 0 < L i k)
    (scaleFactor : ι → ℝ) (nz : ∀ i, scaleFactor i ≠ 0)
    {c k k' : ℝ} (nc : c ≠ 0)
    (base : Tendsto (fun i => optical (p i) (ω i) / material (p i)) F (𝓝 c))
    (old : Tendsto (fun i => scaleFactor i * material (p i)) F (𝓝 k)) (hp : 0 < k)
    (now : Tendsto (fun i => scaleFactor i *
       (material (p i) + (p i).massScale * correction (l i) a (L i) (m i) (N i))) F (𝓝 k'))
    (hn : 0 < k') :
    Tendsto (fun i => ratio (p i) (l i) a (m i) (N i) (fun _ => L i) (u i) (v i)) F (𝓝 c) ↔
    Tendsto (fun i => scaleFactor i * ((p i).massScale *
      correction (l i) a (L i) (m i) (N i))) F (𝓝 0) := by
  let K := fun i => scaleFactor i * material (p i)
  let X := fun i => scaleFactor i * optical (p i) (ω i)
  let d := fun i => scaleFactor i * ((p i).massScale * correction (l i) a (L i) (m i) (N i))
  have b : Tendsto (fun i => X i / K i) F (𝓝 c) :=
    base.congr fun i => (mul_div_mul_left _ _ (nz i)).symm
  have h := unchanged (dL:=fun _ => 0) (dK:=d) b old hp
    (now.congr fun i => mul_add _ _ _) hn
  have eq (i) : ratio (p i) (l i) a (m i) (N i) (fun _ => L i) (u i) (v i) =
      (X i + 0) / (K i + d i) := by
    rw [ratioLaw (side i) a _ _ _ (long i) (same i) (ω i) _ (pos i)]
    unfold X K d
    rw [add_zero,← mul_add,mul_div_mul_left _ _ (nz i)]
  simp_rw [eq]
  rw [h]
  constructor
  · intro t
    have w := (t.neg).div_const c
    simpa only [zero_sub,neg_neg,neg_zero,zero_div,mul_div_cancel_left₀ _ nc] using w
  · intro t
    simpa only [zero_sub,mul_zero,neg_zero] using (t.const_mul c).neg

end LightDeflection.BackgroundScale
