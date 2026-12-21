import LightDeflection.PassageRules
noncomputable section
namespace LightDeflection.PushBalance
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Matter
open LightDeflection.Joint LightDeflection.Ranging LightDeflection.Receiver
open LightDeflection.Passage
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1800000


/-- Exact gain of a small directed push in the first finite difference.
Differentiate the two density factors together with the charge denominator. -/
def gain (i j : CubicSite) (a s : ℝ) :=
  4 * (strength a i s * strength a j s / 361) / (dose i s + dose j s)

theorem gainAlgebra (x y u v b r h a : ℝ) (hb : 0 < b) (hs : 0 < h)
    (hr : 0 < r) (sq : r^2 = b) :
    (4 * (((2*a*(x/(2*r))*h + 2*a*r*u)*(2*a*r*h) +
      2*a*r*h*(2*a*(y/(2*r))*h + 2*a*r*v))/361) * (b*h + b*h) -
    4 * (2*a*r*h*(2*a*r*h)/361) * (x*h + b*u + (y*h + b*v))) / (b*h+b*h)^2 =
    4*a^2/361 * (u+v) := by
  subst b
  field_simp
  ring

theorem gainSlope {i j : CubicSite} (hi : i ≠ 0) (hj : j ≠ 0) (a : ℝ) :
    HasDerivAt (gain i j a) (-(fallScale a * C / S) * (dclock i + dclock j)) 0 := by
  have hp := background_interior.1
  have hs := positiveS
  have d (k : CubicSite) (hk : k ≠ 0) := (loadContinuous k hk).1.hasDerivAt
  have f (k : CubicSite) (hk : k ≠ 0) :=
    (((d k hk).sqrt (show pop 0 k ≠ 0 by rw [popZero]; exact hp.ne')).const_mul
      (2*a)).mul (pitchSlope k hk)
  have q (k : CubicSite) (hk : k ≠ 0) := (d k hk).mul (pitchSlope k hk)
  have ne : dose i 0 + dose j 0 ≠ 0 := by
    simp only [dose,popZero,pitchZero]
    positivity
  have u := ((((f i hi).mul (f j hj)).div_const 361).const_mul 4).div
    ((q i hi).add (q j hj)) ne
  convert u using 1
  · rfl
  · simp only [Pi.mul_apply,Pi.add_apply,popZero,pitchZero]
    rw [gainAlgebra _ _ _ _ _ _ _ _ hp hs (Real.sqrt_pos.mpr hp) (Real.sq_sqrt hp.le)]
    unfold fallScale
    ring

variable {j : CubicSite} (hj : 0 < lateral j) (a v : ℝ)

/-- v is the signed drive, not the resulting velocity. -/
def bias (j : CubicSite) (a : ℝ) :=
  fallScale a * C / S * (dclock (Matter.outward j) + dclock j)

def start (j : CubicSite) (a v : ℝ) := Release.response j a - v * bias j a

theorem first (hj : 0 < lateral j) (a v : ℝ) :
    bodyRate (record hj a v 0 1 (by decide)) = start j a v := by
  obtain ⟨l,r,_⟩ := nearer hj
  obtain ⟨e,w⟩ := radialLink j
  obtain ⟨_,q,d⟩ := recordData hj a v 0 1 (by decide)
  have t : HasDerivAt (fun s => (beat (Matter.outward j) j s).re) 0 0 := by
    simpa using (beatRate _ _ l r 1).1
  have p := (Release.releaseSlope hj a).add (((gainSlope l r a).mul t).const_mul v)
  rw [beatZero] at p
  simp only [Complex.one_re,mul_one,mul_zero,add_zero] at p
  apply (bodySlope _ d q).unique
  convert p.congr_of_eventuallyEq _ using 1
  · unfold start bias
    ring
  · filter_upwards [dynamics e l r w a v,dynamics e l r w a 0] with s x y
    have h : bodyMean (record hj a v 0 1 (by decide)) s =
        2 * acceleration (Matter.outward j) j inwardChart a v s := by
      simp only [bodyMean,record,runBody,Release.pairSet,Finset.sum_range_one,Nat.cast_one,
        div_one,acceleration,path,accel,Release.centerScale]
      ring
    rw [h,Pi.add_apply,Release.meanLaw,x.2.2,y.2.2,Pi.mul_apply]
    unfold linkAccel linkFlow gain
    ring

/-- The even part of the actual moving releases is strictly inward.
This uses the same push with opposite signs, independent of the source. -/
theorem evenPositive (ha : a ≠ 0) :
    let x := bodyRate (record hj a v 0 1 (by decide))
    let y := bodyRate (record hj a (-v) 0 1 (by decide))
    (x + y)/2 = Release.response j a ∧ 0 < (x+y)/2 := by
  dsimp only
  rw [first,first]
  have e : (start j a v + start j a (-v))/2 = Release.response j a := by
    unfold start
    ring
  rw [e]
  exact ⟨rfl,Release.responsePos hj ha⟩

def drag (a : ℝ) := (2 * fallScale a * C / S) * (mu / Real.sqrt 2)

theorem dragPos (ha : a ≠ 0) : 0 < drag a := by
  have hc : 0 < Matter.C := by norm_num [Matter.C,H,M,bath,Stage2.slope,w]
  have hg : 0 < Matter.g := by norm_num [Matter.g,Stage2.slope,w]
  have h := mu_pos
  have hs := positiveS
  unfold drag fallScale Matter.H
  positivity

theorem biasLimit :
    Tendsto (fun n : ℕ => (n:ℝ) * bias (Release.radial n) a) atTop (𝓝 (drag a)) := by
  have t := (Release.radialFar.const_mul (2 * fallScale a * C / S)).sub
    ((Release.adjacentFade a).const_mul (C / (2*S)))
  rw [mul_zero,sub_zero] at t
  apply t.congr
  intro n
  unfold bias Release.response
  ring

theorem firstLimit :
    Tendsto (fun n : ℕ => (n:ℝ) * start (Release.radial n) a v)
      atTop (𝓝 (-(v * drag a))) := by
  have t := (Release.adjacentFade a).sub ((biasLimit a).const_mul v)
  rw [zero_sub] at t
  apply t.congr
  intro n
  unfold start
  ring

theorem opposite (ha : a ≠ 0) (hv : 0 < v) :
    ∀ᶠ n : ℕ in atTop, start (Release.radial n) a v < 0 ∧
      0 < start (Release.radial n) a (-v) := by
  have u := dragPos a ha
  filter_upwards [(firstLimit a v).eventually (gt_mem_nhds (by
      exact neg_neg_of_pos (mul_pos hv u) : -(v * drag a) < 0)),
    (firstLimit a (-v)).eventually (lt_mem_nhds (by rw [neg_mul,neg_neg]; exact mul_pos hv u :
       0 < -(-v * drag a)))] with n l r
  exact ⟨neg_of_mul_neg_right l (Nat.cast_nonneg _),pos_of_mul_pos_right r (Nat.cast_nonneg _)⟩

/-- The charge density in the launch is independent of the push.
Use the same initial radius for the two full records. -/
theorem radius (N : ℕ) (hn : 0 < N) :
    Ranging.baseline (record hj a v 0 N hn) = (lateral j:ℝ)+1 := by
  rw [← Release.radiusLaw hj a]
  have w (k : CubicSite) :
      excess (runBody j a v 0) (history 0) 0 k =
        excess (Release.trial j a 0) (history 0) 0 k := by
    rw [runBody,Release.trial,(matterStart _ _ _ k).self_of_nhds,
      (matterStart _ (driveAt j 0) _ k).self_of_nhds]
  simp only [Ranging.baseline,record,Release.probe,Matter.center,amount,Matter.moment,w]

def late (hj : 0 < lateral j) (a v : ℝ) (N : ℕ) :=
  Passage.track hj a v N - Passage.track hj a v 1

theorem accumulated (N : ℕ) (hn : 0 < N) :
    bodyRate (record hj a v 0 N hn) =
      (start j a v + late hj a v N) / N := by
  have e := first hj a v
  rw [Passage.window,Nat.zero_add,Nat.cast_one,div_one] at e
  rw [Passage.window,Nat.zero_add,← e,late]
  ring

/-- No choice of angular data enters the conversion of the first update.
The observation has n updates at radius 2n+1 labels. -/
def weight (n : ℕ) :=
  (2*(n:ℝ)+1)^2 * (legTime 76 n / rate)^2 / (n:ℝ)

def front (a v : ℝ) (n : ℕ) := weight n * start (Release.radial n) a v

def limitKick (a v T : ℝ) := (2:ℝ)^2 * (T / rate)^2 * (-(v * drag a))

theorem frontLimit {T : ℝ} (time : Tendsto (fun n => legTime 76 n) atTop (𝓝 T)) :
    Tendsto (front a v) atTop (𝓝 (limitKick a v T)) := by
  have m : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    tendsto_natCast_atTop_atTop
  have f := (((m.const_add 2).pow 2).mul ((time.div_const rate).pow 2)).mul (firstLimit a v)
  rw [add_zero] at f
  apply f.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have y : (n:ℝ) ≠ 0 := by positivity
  unfold front weight
  field_simp

/-- Shifting the start by one update leaves the zero-source radius unchanged. -/
theorem nextRadius (N : ℕ) (hn : 0 < N) :
    Ranging.baseline (record hj a v 1 N hn) = (lateral j:ℝ)+1 := by
  have b := environment.self_of_nhds.1
  have e := (shortCenter (pairDressed _ (driveAt j v) a b) (radialLink j).1
    rfl (noOuter _ _ _ b) Release.axis).1
  rw [← radius hj a v N hn]
  exact congrArg Neg.neg e

theorem handoff (N : ℕ) (h : 1 < N) :
    bodyRate (record hj a v 0 N (by omega)) =
      start j a v / N + (1 - (N:ℝ)⁻¹) * bodyRate (record hj a v 1 (N-1) (by omega)) := by
  rw [accumulated,Passage.window,show 1 + (N-1) = N by omega,late,
    Nat.cast_sub (by omega),Nat.cast_one]
  have z : (1:ℝ) < N := by exact_mod_cast h
  have y : (N:ℝ)-1 ≠ 0 := by linarith
  have x : (N:ℝ) ≠ 0 := by linarith
  field_simp

/-- These are two readouts of a single evolving body and the same beam.
The first includes the launch. The second omits precisely the first kick. -/
def windows (a v : ℝ) (n : ℕ) (p q : Sample) : Prop :=
  ∃ (h : 1 < n) (y : 0 < lateral (Release.radial n)),
    p.p = record y a v 0 n (Nat.lt_trans Nat.zero_lt_one h) ∧
    q.p = record y a v 1 (n-1) (Nat.sub_pos_of_lt h) ∧
    Passage.beam p = Passage.beam q

theorem timedLaw (p : Sample) (n : ℕ) (s : Smooth p.p) :
    timed p n = Ranging.baseline p.p ^ 2 * (legTime 76 n / rate)^2 * bodyRate p.p := by
  rw [timed,pull,(bodyData _ s p.smoothAmount).2]
  ring

theorem pairedWindows {n : ℕ} {p q : Sample} (h : windows a v n p q) :
    timed p n = front a v n + (1-(n:ℝ)⁻¹) * timed q n := by
  obtain ⟨hn,hj,e,f,_⟩ := h
  have r : (lateral (Release.radial n):ℝ)+1 = 2*(n:ℝ)+1 := by
    simp [lateral,Release.radial]
    ring
  have sp : Smooth p.p := by rw [e]; exact (recordData hj a v 0 n (by omega)).1
  have sq : Smooth q.p := by rw [f]; exact (recordData hj a v 1 (n-1) (by omega)).1
  rw [timedLaw p n sp,timedLaw q n sq,e,f,radius,nextRadius,r,handoff hj a v n hn,front,weight]
  ring

theorem pairedReadout {n : ℕ} {p q : Sample} (h : windows a v n p q) :
    (Passage.beam p - timed p n) - (Passage.beam q - timed q n) =
      -front a v n + (n:ℝ)⁻¹ * timed q n := by
  rw [pairedWindows a v h]
  obtain ⟨_,_,_,_,e⟩ := h
  rw [e]
  ring

theorem negativeKick (ha : a ≠ 0) (hv : 0 < v) {T : ℝ} (ht : 0 < T) :
    limitKick a v T < 0 := by
  have d := dragPos a ha
  have z := ratePos
  unfold limitKick
  exact mul_neg_of_pos_of_neg (by positivity) (neg_neg_of_pos (mul_pos hv d))

variable {T : ℝ} (time : Tendsto (fun n => legTime 76 n) atTop (𝓝 T))
  (p q : ℕ → Sample) (h : ∀ᶠ n in atTop, windows a v n (p n) (q n))

include h time in
theorem gap {A : ℝ} (after : Tendsto (fun n => timed (q n) n) atTop (𝓝 A)) :
    Tendsto (fun n => (Passage.beam (p n) - timed (p n) n) -
      (Passage.beam (q n) - timed (q n) n)) atTop (𝓝 (-limitKick a v T)) := by
  have m : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have y := (frontLimit a v time).neg.add (m.mul after)
  rw [zero_mul,add_zero] at y
  apply y.congr'
  filter_upwards [h] with n u
  exact (pairedReadout a v u).symm

include h time in
theorem incompatible (ha : a ≠ 0) (hv : 0 < v) (ht : 0 < T)
    {A : ℝ} (after : Tendsto (fun n => timed (q n) n) atTop (𝓝 A))
    (matchAfter : Tendsto (fun n => Passage.beam (q n) - timed (q n) n) atTop (𝓝 0)) :
    ¬ Tendsto (fun n => Passage.beam (p n) - timed (p n) n) atTop (𝓝 0) := by
  intro matchAll
  have e := tendsto_nhds_unique (gap a v time p q h after) (matchAll.sub matchAfter)
  rw [sub_self,neg_eq_zero] at e
  exact (negativeKick a v ha hv ht).ne e

/-- Construct both aligned readings from any one available optical record. -/
theorem realize (l : Sample) {n : ℕ} (hn : 1 < n) (ht : 0 < legTime 76 n) :
    ∃ p q : Sample, Aligned p n ∧ Aligned q n ∧ windows a v n p q := by
  have y : 0 < lateral (Release.radial n) := by
    simp [Release.radial,lateral]
    omega
  have z : 0 < (lateral (Release.radial n):ℝ) + 1 := by
    have : 0 < (lateral (Release.radial n):ℝ) := by exact_mod_cast y
    positivity
  have make (m k : ℕ) (hk : 0 < k)
      (pos : 0 < Ranging.baseline (record y a v m k hk)) :
      ∃ p : Sample, Aligned p n ∧ p.p = record y a v m k hk ∧
        optical p 0 = unitLength n * l.x.b * lightRate l.x 0 l.incoming l.outgoing := by
    obtain ⟨_,d,c⟩ := recordData y a v m k hk
    let t := {l with p := record y a v m k hk, smoothChange := c, smoothAmount := d}
    obtain ⟨p,h,_,e,f⟩ := alignSample t n (by omega) ht rfl pos
    exact ⟨p,h,e,f 0⟩
  obtain ⟨p,hp,e,u⟩ := make 0 n (by omega) (by rw [radius]; exact z)
  obtain ⟨q,hq,f,w⟩ := make 1 (n-1) (by omega) (by rw [nextRadius]; exact z)
  have r := opticalLaw p hp 0
  rw [u,← w,opticalLaw q hq] at r
  exact ⟨p,q,hp,hq,hn,y,e,f,mul_left_cancel₀ (by positivity : (1:ℝ)/Real.sqrt 2 ≠ 0) r.symm⟩

/- If the launch-inclusive mean stays nonnegative, the later response
must overcome a fixed deficit at any fixed inward push. -/
include h time in
theorem laterFloor (ha : a ≠ 0) (hv : 0 < v) (ht : 0 < T) :
    0 < -(limitKick a v T)/2 ∧
    ∀ᶠ n in atTop, 0 ≤ timed (p n) n → -(limitKick a v T)/2 < timed (q n) n := by
  have z := negativeKick a v ha hv ht
  refine ⟨by linarith,?_⟩
  filter_upwards [h,(frontLimit a v time).eventually
    (gt_mem_nhds (show limitKick a v T < limitKick a v T / 2 by linarith)),
    eventually_gt_atTop 1] with n w x hn
  intro y
  rw [pairedWindows a v w] at y
  have t : (1:ℝ) < n := by exact_mod_cast hn
  have g : 0 < 1-(n:ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ t)
  have m : -(limitKick a v T)/2 < (1-(n:ℝ)⁻¹) * timed (q n) n := by linarith
  have r : 0 < timed (q n) n := pos_of_mul_pos_right (by linarith :
      0 < (1-(n:ℝ)⁻¹) * timed (q n) n) g.le
  exact m.trans_le (mul_le_of_le_one_left r.le (sub_le_self _ (by positivity)))

/-- Take this limit after the fixed-push refinement calculation. -/
theorem slowLimit (T : ℝ) : Tendsto (fun v => limitKick a v T) (𝓝 0) (𝓝 0) := by
  have c : Continuous (fun v => limitKick a v T) := by unfold limitKick; fun_prop
  simpa [limitKick] using c.tendsto 0

theorem pairedFront (n : ℕ) :
    (front a v n + front a (-v) n) / 2 = front a 0 n := by
  unfold front start
  ring

/-- Even at fixed nonzero push magnitude, opposite directions remove
the launch term from the limiting average. No time symmetry is assumed. -/
theorem evenWindow (p q u w : ℕ → Sample)
    (hp : ∀ᶠ n in atTop, windows a v n (p n) (q n))
    (hu : ∀ᶠ n in atTop, windows a (-v) n (u n) (w n))
    {T : ℝ} (time : Tendsto (fun n => legTime 76 n) atTop (𝓝 T))
    {A : ℝ} (later : Tendsto (fun n => (timed (q n) n + timed (w n) n)/2) atTop (𝓝 A)) :
    Tendsto (fun n => (timed (p n) n + timed (u n) n)/2) atTop (𝓝 A) := by
  have m : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have z : limitKick a 0 T = 0 := by simp [limitKick]
  have t := (frontLimit a 0 time).add ((m.const_sub 1).mul later)
  rw [z,sub_zero,one_mul,zero_add] at t
  apply t.congr'
  filter_upwards [hp,hu] with n e f
  simp only [pairedWindows a v e,pairedWindows a (-v) f,← pairedFront a v n]
  ring

/-- Without assuming convergence of the later reading, a beam that agrees
with both drive signs must pay for their entire odd response. -/
theorem requiredOdd {n : ℕ} {p q u w : Sample}
    (hp : windows a v n p q) (hu : windows a (-v) n u w)
    (same : Passage.beam p = Passage.beam u) :
    |(1-(n:ℝ)⁻¹) * (timed q n - timed w n) -
       2 * weight n * v * bias (Release.radial n) a| ≤
      |Passage.beam p - timed p n| + |Passage.beam u - timed u n| := by
  have e : (1-(n:ℝ)⁻¹) * (timed q n - timed w n) -
      2 * weight n * v * bias (Release.radial n) a =
      (Passage.beam u - timed u n) - (Passage.beam p - timed p n) := by
    rw [same,pairedWindows a v hp,pairedWindows a (-v) hu]
    unfold front start
    ring
  rw [e,add_comm]
  exact abs_sub _ _

end LightDeflection.PushBalance
