import Checks.BeamChannels
import LightDeflection.PairScope
import LightDeflection.ClockWindow
import LightDeflection.LowTrain
noncomputable section
namespace LightDeflection.ClockFrequency
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic hiding ratio
open LightDeflection.Dynamic.Flyby hiding light
open LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.MaxwellReuse LightDeflection.PulseComparison
open LeanMetric (alpha circle)
open LightDeflection.BranchID (light other)
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1000000

open LightDeflection.PulseSpeed (circleTimes circleNorm)
open BranchID (Path low high full)
open LeanMetric (reference_rotors)
open EntranceTiming (tickRate)

/-- Every continuous positive-frequency root on this uniform path
    that starts on the Maxwell phase has the same label. -/
def Follows (y : BranchID.Path → ℝ) : Prop :=
  Continuous y ∧ y BranchID.empty = Modes.phase ∧
    ∀ q, y q ∈ Set.Icc 0 Real.pi ∧ BranchID.F q (y q) = 0

theorem unique (y : BranchID.Path → ℝ) : Follows y ↔ y = low := by
  constructor
  · rintro ⟨c,h,r⟩
    funext q
    have hq : BranchID.empty ≤ q := q.property.1
    have s : y q < Real.pi/2 := by
      by_contra! bad
      have a : y BranchID.empty ≤ Real.pi/2 := by
        rw [h,← BranchID.vacuum.1]
        exact (BranchID.lowSpec _).1.2.le
      obtain ⟨v,_,e⟩ := intermediate_value_Icc hq c.continuousOn ⟨a,bad⟩
      have x := (r v).2
      rw [e] at x
      exact (BranchID.sep v).2.2.2.1.ne x
    exact (BranchID.lowOnly q ⟨(r q).1.1,s.le⟩ (r q).2).symm
  · rintro rfl
    refine ⟨BranchID.tracks.1,BranchID.vacuum.1,fun q => ?_⟩
    obtain ⟨⟨a,b⟩,e⟩ := BranchID.lowSpec q
    exact ⟨⟨a.le,by linarith [Real.pi_pos]⟩,e⟩

theorem identified {y : BranchID.Path → ℝ} (h : Follows y) :
    Wave.Radiation (mode exampleLaunch) ∧
    y full = light ∧ y full ≠ other ∧ 0 < velocity other ∧
    2 * velocity other < velocity (y full) ∧
    2 * MaxwellRay.bendScale * MaxwellRay.net (y full) < -0.15 := by
  rw [(unique y).mp h]
  obtain ⟨l,g⟩ := BranchID.populated
  have e := twiceAsFast l g
  rw [(lowSpeed l).2,(highSpeed g).2] at e
  exact ⟨incident _,rfl,(l.2.1.trans g.1).ne,
    (PulseComparison.highSpeed g).2 ▸ inv_pos.mpr (PulseComparison.highSpeed g).1,
    e, BeamChannels.firstMargin⟩

/-- Signed principal phase in radians of two nonzero transverse χ samples.
    The incident wave has decreasing phase. Rates divide by positive
    elapsed time. The definitions are used only on valid windows. -/
def advance (u v : ℂ) : ℝ :=
  let z := v/u
  let r := Real.arccos (z.re / ‖z‖)
  if z.im ≤ 0 then r else -r

def cycles (θ time : ℝ) := θ / (2*Real.pi*time)

theorem phaseRead {u v : ℂ} {θ : ℝ} (hu : u ≠ 0)
    (hv : v = circle (-θ) * u) (p : 0 < θ) (q : θ < Real.pi) :
    v ≠ 0 ∧ advance u v = θ := by
  have nz : circle (-θ) ≠ 0 := norm_pos_iff.mp (by rw [circleNorm]; norm_num)
  rw [hv]
  refine ⟨mul_ne_zero nz hu,?_⟩
  simp only [advance,mul_div_cancel_right₀ _ hu,circleNorm,div_one]
  have t : (circle (-θ)).im ≤ 0 := by
    change Real.sin (-θ) ≤ 0
    rw [Real.sin_neg]
    exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi p.le q.le)
  rw [ite_eq_left t]
  change Real.arccos (Real.cos (-θ)) = θ
  rw [Real.cos_neg,Real.arccos_cos p.le q.le]

def vacuumRate := cycles (Real.arccos (350/361)) Wave.tick

/-- Both actual prepared layers at either of the two Maxwell launch sites. -/
theorem launch (j i : CubicSite) (s : ℝ) (hi : i ∈ tandem j) :
    let q := lit (setup j) s
    Receiver.watch q i 1 = Wave.tick ∧ (q 0).chi i 0 ≠ 0 ∧ (q 1).chi i 0 ≠ 0 ∧
    cycles (advance ((q 0).chi i 0) ((q 1).chi i 0)) (Receiver.watch q i 1) = vacuumRate := by
  intro q
  have left : depth i ≤ depth j := by
    rcases Finset.mem_insert.mp hi with e|e
    · exact le_of_eq (congrArg depth e)
    rw [Finset.mem_singleton.mp e,retreat]; omega
  have step : tickRate q 1 i = 1 := by
    change Real.sqrt (density ((q 1).chi i))/19 = 1
    have e : (q 1).chi i = (beam exampleLaunch (Real.pi/3) 1).chi i := by
      simp [q,lit,setup,pair,packet,cross,Dynamic.join,evolve,source,prepared,left,hi]
    rw [e]
    change Real.sqrt (density (Wave.carrier (mode exampleLaunch) (waveAngle (Real.pi/3) 1 i)))/19 = 1
    rw [Wave.carrier_density,show (361:ℝ) = 19^2 by norm_num,Real.sqrt_sq (by norm_num)]
    norm_num
  have w : Receiver.watch q i 1 = Wave.tick := by simp [Receiver.watch,step]
  let x := LeanDirac.latticePhase (Wave.scale (Real.pi/3) ray) i
  have l (n : ℕ) (hn : n = 0 ∨ n = 1) :
      (q n).chi i 0 = circle (x - n*Modes.phase) := by
    rw [show (q n).chi i 0 = _ from RefinedFlight.seed j i s hi n hn]
    simp [x,beam,Wave.history,Wave.carrier,Wave.profile,Wave.tangent,mode,exampleLaunch,
      circle,Modes.phase,ray]
  have t : (q 0).chi i 0 ≠ 0 := norm_pos_iff.mp (by rw [l 0 (.inl rfl),circleNorm];norm_num)
  have d : (q 1).chi i 0 = circle (-Modes.phase) * (q 0).chi i 0 := by
    rw [l 1 (.inr rfl),l 0 (.inl rfl),circleTimes]
    congr 1
    push_cast
    ring
  obtain ⟨ne,r⟩ := phaseRead t d phaseForward.1 phaseForward.2
  refine ⟨w,t,ne,?_⟩
  have c : Real.cos Modes.phase = 350/361 := vacPhase.1
  rw [r,w,vacuumRate,← c,Real.arccos_cos phaseForward.1.le phaseForward.2.le]

#print axioms identified
#print axioms launch

/-- The laboratory phase advance is not the rotating-frame eigenvalue. -/
def refPhase := Real.arccos alpha.re
def beat (y : ℝ) := y - refPhase
def rate (y : ℝ) := cycles (beat y) Receiver.firstGap

theorem rotation : circle refPhase = alpha ∧ 0 ≤ refPhase ∧ refPhase ≤ Real.pi := by
  obtain ⟨l,r,i,_⟩ := alphaBounds
  have h := Real.arccos_nonneg alpha.re
  have u := Real.arccos_le_pi alpha.re
  refine ⟨?_,h,u⟩
  have c : Real.cos refPhase = alpha.re := Real.cos_arccos (by linarith) (by linarith)
  have v := Real.sin_nonneg_of_nonneg_of_le_pi h u
  apply Complex.ext
  · exact c
  change Real.sin refPhase = _
  have eq := Real.sin_sq_add_cos_sq refPhase
  rw [c] at eq
  change 0 ≤ Real.sin refPhase at v
  nlinarith only [eq,unitParts reference_rotors.1,i,v]

theorem lab (y : ℝ) : circle (-(beat y)) = alpha * circle (-y) := by
  rw [← rotation.1,circleTimes]
  unfold beat; congr 1; ring

theorem frequencyRange : 0 < beat light ∧ beat light < beat other ∧ beat other < Real.pi := by
  obtain ⟨l,h⟩ := BranchID.populated
  have r := lowIm l
  change (alpha * circle (-light)).im < _ at r
  rw [← lab] at r
  change Real.sin (-(beat light)) < _ at r
  refine ⟨?_,sub_lt_sub_right (l.2.1.trans h.1) _,(sub_le_self other rotation.2.1).trans_lt h.2.1⟩
  by_contra! w
  have q : -(beat light) ≤ Real.pi := by
    unfold beat
    linarith only [show 0 < light from l.1,rotation.2.2]
  linarith only [r,Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr w) q]

/-- Apply the actual tangent-wave solutions at this pitch to a stationary
    receiver, timing them in the *reference* populated background. -/
def Reads (q : History) (y : ℝ) := ∀ n i,
  (q n).chi i 0 ≠ 0 ∧ (q (n+1)).chi i 0 ≠ 0 ∧
  cycles (advance ((q n).chi i 0) ((q (n+1)).chi i 0)) Receiver.firstGap = rate y

theorem uniform (q : History) (y k : ℝ) (p : 0 < beat y) (r : beat y < Real.pi)
    (samples : ∀ n i, (q n).chi i 0 = alpha^n * circle ((depth i:ℝ)*k - n*y)) :
    Reads q y := by
  intro n i
  have nz : alpha ≠ 0 := by
    rw [← rotation.1]
    exact norm_pos_iff.mp (by rw [circleNorm];norm_num)
  have u : (q n).chi i 0 ≠ 0 := by
    rw [samples]
    exact mul_ne_zero (pow_ne_zero _ nz) (norm_pos_iff.mp (by rw [circleNorm];norm_num))
  have step : (q (n+1)).chi i 0 = circle (-(beat y)) * (q n).chi i 0 := by
    rw [samples,samples,lab,pow_succ]
    rw [show (depth i:ℝ)*k - ((n+1:ℕ):ℝ)*y = -y + ((depth i:ℝ)*k - n*y) by
      push_cast;ring,← circleTimes]
    ring
  obtain ⟨v,w⟩ := phaseRead u step p r
  exact ⟨u,v,by rw [w];rfl⟩

theorem populatedReadings :
    (∃ q, LowTone light q ∧ Reads q light) ∧
    (∃ q, PulseSpeed.Tone other q ∧ Reads q other) ∧
    rate light < rate other := by
  obtain ⟨l,h⟩ := BranchID.populated
  obtain ⟨p,a⟩ := (lowToneExists l).self_of_nhds
  obtain ⟨q,b⟩ := (PulseSpeed.toneExists h).self_of_nhds
  obtain ⟨x,y,z⟩ := frequencyRange
  exact ⟨⟨p,a,uniform p _ _ x (y.trans z) a.2⟩,
    ⟨q,b,uniform q _ _ (x.trans y) z b.2⟩,
    div_lt_div_of_pos_right y (mul_pos (by positivity) Receiver.firstGapPos)⟩

#print axioms populatedReadings

open LeanMetric (reference_data dt pop0 beta radius0)
open PulseSpeed (t₀)

theorem lowCos : 0.886 < Real.cos (beat light) ∧ Real.cos (beat light) < 0.892 := by
  obtain ⟨_,_,p,q,l,h,_⟩ := reference_data
  have r : 0.922 < alpha.re ∧ alpha.re < 0.924 := by
    unfold alpha LeanMetric.rotor dt
    simp only
    constructor <;> linarith
  have s : 7 < pop0 := by nlinarith only [Modes.base.1,Stability.bathRange.1,p]
  have d : 0.069 < t₀ * PulseSpeed.A ∧ t₀ * PulseSpeed.A < 0.072 := by
    unfold t₀ dt PulseSpeed.A LeanMetric.m11
    constructor <;> nlinarith only [s,q]
  have v : rowA light = -ratio light*mix0 := by
    rw [ratio,neg_div,neg_neg,div_mul_cancel₀ _ smallCoeffs.1.ne']
  unfold rowA PulseSpeed.a at v
  rw [shiftReal,← lab] at v
  change 2 * (alpha.re - Real.cos (-(beat light))) - _ = _ at v
  rw [Real.cos_neg] at v
  have a : 0 < ratio light := BeamChannels.gap.1
  have b : ratio light < 1/10 := BeamChannels.gap.2.1
  constructor <;> nlinarith only [v,r.1,r.2,d.1,d.2,a,b,smallCoeffs.1,smallCoeffs.2.1]

theorem highReal : 0 < Real.cos (beat other) ∧ Real.cos (beat other) < 0.15 := by
  have h : PulseSpeed.High other := BranchID.populated.2
  have r : 0.595 < beta.re := by
    have g := reference_data.2.2.2.2.2.2.2
    unfold beta LeanMetric.rotor dt
    simp only
    linarith
  have s : beta.im < 0.805 := by nlinarith only [unitParts reference_rotors.2.1,r]
  have m : rowB other < 0.001 := by
    by_contra! hn
    have n := highRatio h
    linarith only [(rowIdentities h.2.2.2.2).2.1,smallCoeffs.2.1,n,
      mul_le_mul_of_nonneg_left hn (by linarith : 0 ≤ -ratio other)]
  have d : t₀*PulseSpeed.B < 0.039 := by norm_num [t₀,dt,PulseSpeed.B,LeanMetric.m22,radius0]
  unfold rowB PulseSpeed.b at m
  rw [shiftReal] at m
  have x : 0.575 < (beta * circle (-other)).re := by linarith only [m,d,r]
  have c := highCos h
  have p := Real.sin_pos_of_pos_of_lt_pi (by linarith [h.1,Real.pi_pos] : 0 < other) h.2.1
  have u : Real.sin other ≤ 0.96 := by nlinarith only [Real.sin_sq_add_cos_sq other,c]
  simp only [Complex.mul_re,circle,Real.cos_neg,Real.sin_neg] at x
  have t : -0.34 < Real.cos other := by
    linarith only [x,u,mul_lt_mul_of_neg_right r (by linarith : Real.cos other < 0),
      mul_lt_mul_of_pos_right s p]
  have v : 0.94 < Real.sin other := by nlinarith only [Real.sin_sq_add_cos_sq other,c,p,t]
  rw [← Real.cos_neg]
  change 0 < (circle (-(beat other))).re ∧ (circle (-(beat other))).re < 0.15
  rw [lab]
  simp only [Complex.mul_re,circle,Real.cos_neg,Real.sin_neg]
  obtain ⟨a,b,l,k⟩ := alphaBounds
  constructor <;> nlinarith only [a,b,l,k,c,t,u,v]

theorem angles :
    (0.246 < Modes.phase ∧ Modes.phase < 0.249) ∧
    (0.464 < beat light ∧ beat light < 0.49) ∧
    (1.41 < beat other ∧ beat other < Real.pi/2) := by
  have pk := Real.pi_gt_d2
  have c : Real.cos Modes.phase = 350/361 := vacPhase.1
  obtain ⟨l,m,h⟩ := frequencyRange
  have test (x y : ℝ) (_hx : 0 ≤ x) (hy : 0 ≤ y) (sm : y ≤ 1)
      (cmp : 1 - y^2 / 2 + y^4 * (5/96) < Real.cos x) (xp : x ≤ Real.pi) : x < y := by
    by_contra! bad
    have z := (abs_le.mp (Real.cos_bound (show |y| ≤ 1 by rwa [abs_of_nonneg hy]))).2
    rw [abs_of_nonneg hy] at z
    linarith only [Real.cos_le_cos_of_nonneg_of_le_pi hy xp bad,z,cmp]
  have lower (x y : ℝ) (pos : 0 ≤ x) (_hy : 0 ≤ y) (yp : y ≤ Real.pi)
      (cmp : Real.cos x < 1-y^2/2) : y < x := by
    by_contra! bad
    exact (cmp.trans_le Real.one_sub_sq_div_two_le_cos).not_ge
      (Real.cos_le_cos_of_nonneg_of_le_pi pos yp bad)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · exact lower _ _ phaseForward.1.le (by norm_num) (by linarith) (by rw [c];norm_num)
  · exact test _ _ phaseForward.1.le (by norm_num) (by norm_num) (by rw [c];norm_num) phaseForward.2.le
  · exact lower _ _ l.le (by norm_num) (by linarith) (by linarith only [lowCos.2])
  · exact test _ _ l.le (by norm_num) (by norm_num) (by linarith only [lowCos.1]) (m.trans h).le
  · have t := (abs_le.mp (Real.sin_bound (show |(0.16:ℝ)| ≤ 1 by norm_num))).1
    norm_num at t
    have a : Real.cos (beat other) < Real.cos (Real.pi/2 - 0.16) := by
      rw [Real.cos_pi_div_two_sub]
      linarith only [t,highReal.2]
    by_contra! bad
    exact a.not_ge (Real.cos_le_cos_of_nonneg_of_le_pi (l.trans m).le (by linarith) (by linarith))
  · by_contra! bad
    have z := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) h.le bad
    rw [Real.cos_pi_div_two] at z
    exact highReal.1.not_ge z

/-- Cycles per unit on the existing χ clock, without a conversion to seconds. -/
theorem intervals :
    (0.74 < vacuumRate ∧ vacuumRate < 0.76) ∧
    (1.75 < rate light ∧ rate light < 1.87) ∧
    (5.3 < rate other ∧ rate other < 6) := by
  have c : Real.cos Modes.phase = 350/361 := vacPhase.1
  have x : Wave.tick = 1/19 := rfl
  have v : 0 < 2*Real.pi*Wave.tick := by rw [x];positivity
  have p : 0 < 2*Real.pi*Receiver.firstGap := mul_pos (by positivity) Receiver.firstGapPos
  obtain ⟨⟨a,b⟩,⟨l,r⟩,⟨h,g⟩⟩ := angles
  unfold vacuumRate rate cycles
  rw [← c,Real.arccos_cos phaseForward.1.le phaseForward.2.le,
    lt_div_iff₀ v,div_lt_iff₀ v,lt_div_iff₀ p,div_lt_iff₀ p,lt_div_iff₀ p,div_lt_iff₀ p]
  unfold Receiver.firstGap
  rw [x]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    linarith only [a,b,l,r,h,g,Real.pi_lt_d2,Real.pi_gt_d2]

/-- A common conversion of time units rescales both frequencies. -/
theorem timeUnits (θ t seconds : ℝ) :
    cycles θ (seconds*t) = cycles θ t / seconds := by
  unfold cycles; ring

/-- A finite readout uses the actual phase increments at the station.
    The first sample starts at k+1 so k is the native force index. -/
def samples (q : History) (i : CubicSite) (k N : ℕ) :=
  ∑ n ∈ Finset.range N, advance ((q (k+n+1)).chi i 0) ((q (k+n+2)).chi i 0)

def elapsed (q : History) (i : CubicSite) (k N : ℕ) :=
  Receiver.watch q i (k+N+1) - Receiver.watch q i (k+1)

def valid (q : History) (i : CubicSite) (k N : ℕ) :=
  0 < elapsed q i k N ∧ ∀ n ≤ N, (q (k+n+1)).chi i 0 ≠ 0

def reading (q : History) (i : CubicSite) (k N : ℕ) :=
  cycles (samples q i k N) (elapsed q i k N)

def response (j i : CubicSite) (s : ℝ) (n : ℕ) :=
  let u := OpticalReflection.wave (setup j) s
  let z := 2 + (OpticalReflection.drive (setup j) s n i - u n i) / u (n+1) i
  advance 1 z

theorem stepRead (x y z d : ℂ) (hy : y ≠ 0) (hz : z = 2*y - x + d) :
    advance y z = advance 1 (2 + (d-x)/y) := by
  have e : z / y = 2 + (d-x)/y := by rw [hz]; field_simp;ring
  simp only [advance,e,div_one]

theorem watchEq (j i : CubicSite) (s : ℝ) (n : ℕ) :
    Receiver.watch (lit (setup j) s) i n =
      Receiver.durationAt (ObserverAudit.stationShot j) i s n := rfl

/-- Reference time between successive updates on a populated station
    prior to arrival. This does not extend the clean clock through the pulse. -/
theorem referenceTime (j i : CubicSite) (n : ℕ)
    (quiet : depth j + 2*(n:ℤ) < depth i) :
    Receiver.watch (lit (setup j) 0) i (n+1) - Receiver.watch (lit (setup j) 0) i n =
      Receiver.firstGap := by
  have h : tickRate (lit (setup j) 0) (n+1) i = χref / 19 :=
    EntranceTiming.controlClock exampleLaunch (Real.pi/3) (tandem j) (depth j) n i quiet
  rw [Receiver.watch,Receiver.watch,Finset.sum_range_succ,h,Receiver.firstGap]
  ring

attribute [local irreducible] lit Receiver.clockChange

theorem actual (j i : CubicSite) (m : ℕ) (quiet : depth j + 2*(m:ℤ) ≤ depth i) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ k N : ℕ, m ≤ k+1 →
      valid (lit (setup j) s) i k N →
      let change := Receiver.clockChange (ObserverAudit.stationShot j) i s m
      reading (lit (setup j) s) i k N =
        cycles (∑ n ∈ Finset.range N, response j i s (k+n))
          (Wave.tick * N * (rad s i/19) + (change (k+N+1) - change (k+1))) := by
  filter_upwards [Receiver.clockSplit (ObserverAudit.stationShot j) i m quiet] with s c
  intro k N hk ok change
  have time : elapsed (lit (setup j) s) i k N =
      Wave.tick * N * (rad s i/19) + (change (k+N+1) - change (k+1)) := by
    rw [elapsed,watchEq,watchEq,c _ (by omega),c _ hk]
    unfold change
    push_cast
    ring
  rw [reading,time]
  refine congrArg (fun θ => cycles θ (Wave.tick * N * (rad s i/19) + (change (k+N+1) - change (k+1)))) ?_
  unfold samples
  apply Finset.sum_congr rfl
  intro n hn
  exact stepRead _ _ _ _ (ok.2 n (Finset.mem_range.mp hn).le)
    (OpticalReflection.evolveStep (setup j) s i (k+n))

#print axioms intervals
#print axioms actual

/-- The gap holds for every characteristic root, not just the two
    forward branches at the selected pitch. Take the absolute frequency
    to cover waves with either sense of rotation. -/
theorem spectralFloor {L : ℝ} {z u : ℂ} (lo : 0 < L) (hi : L ≤ 96)
    (hz : z ∈ (characteristic L).roots.toFinset) (hu : u ≠ 0) :
    let θ := advance u (alpha*z*u)
    Modes.phase < |θ| ∧ 1.47 < |cycles θ Receiver.firstGap| := by
  intro θ
  obtain ⟨sq,g⟩ := labGap lo hi hz
  rw [Complex.normSq_eq_norm_sq] at sq
  have nz : ‖alpha*z‖ = 1 := by nlinarith only [sq,norm_nonneg (alpha*z)]
  have ca : alpha.re < 1 - 55/722 := by
    have k := reference_data.2.2.2.2.1
    unfold alpha LeanMetric.rotor dt
    simp only
    linarith
  have edge : 0.39 < Real.arccos (alpha*z).re := by
    have low := (abs_le.mp (Complex.abs_re_le_norm (alpha*z))).1
    rw [nz] at low
    have top : (alpha*z).re ≤ 1 := by linarith
    by_contra! bad
    have m := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) (by linarith [Real.pi_gt_three]) bad
    rw [Real.cos_arccos low top] at m
    linarith only [g,m,ca,Real.one_sub_sq_div_two_le_cos (x:=0.39)]
  have ang : |θ| = Real.arccos (alpha*z).re := by
    simp only [θ,advance,mul_div_cancel_right₀ _ hu,nz,div_one]
    split <;> simp [abs_of_nonneg (Real.arccos_nonneg _)]
  have p := mul_pos (mul_pos (show (0:ℝ) < 2 by norm_num) Real.pi_pos) Receiver.firstGapPos
  rw [cycles,abs_div,abs_of_pos p,ang,lt_div_iff₀ p]
  refine ⟨by linarith only [angles.1.2,edge],?_⟩
  unfold Receiver.firstGap
  rw [show Wave.tick = 1/19 by rfl]
  linarith only [edge,Real.pi_lt_d2]

/-- In particular there is no pitch in this family that transmits the
    incoming monochromatic multiplier unchanged as a single bulk mode. -/
theorem noMatch {e : ℝ} (he : 0 < e) (hp : e < Real.pi)
    {z : ℂ} (hz : z ∈ (characteristic (symbol e)).roots.toFinset) :
    alpha*z ≠ circle (-Modes.phase) ∧
    ∀ u : ℂ, u ≠ 0 → vacuumRate < |cycles (advance u (alpha*z*u)) Receiver.firstGap| := by
  obtain ⟨lo,hi⟩ := diagonalBand he hp
  constructor
  · intro eq
    have a := (spectralFloor lo hi hz (show (1:ℂ) ≠ 0 by norm_num)).1
    rw [eq,(phaseRead one_ne_zero rfl phaseForward.1 phaseForward.2).2,
      abs_of_pos phaseForward.1] at a
    exact (lt_irrefl _ a)
  · intro u hu
    exact lt_trans (by linarith only [intervals.1.2] : vacuumRate < 1.47)
      (spectralFloor lo hi hz hu).2

#print axioms noMatch
#print axioms timeUnits

/-- A frequency test independent of the sign of gravity. Among the
    positive roots at the launch pitch only one falls into this band.
    The coefficient in the conclusion is the isolated ray formula. -/
theorem byClock (y : ℝ) (p : y ∈ Set.Icc 0 Real.pi) (root : BranchID.F full y = 0)
    (observed : 1.75 < rate y ∧ rate y < 1.87) :
    y = light ∧ (∃ f, Follows f ∧ f full = y) ∧
    2 * MaxwellRay.bendScale * MaxwellRay.net y < 0 ∧
    2 * MaxwellRay.bendScale * MaxwellRay.net y ≠ 4 := by
  have eq : y = light := by
    rcases le_total y (Real.pi/2) with l|r
    · exact (BranchID.lowOnly full ⟨p.1,l⟩ root).symm
    · have e : y = other := (BranchID.highOnly full ⟨r,p.2⟩ root).symm
      rw [e] at observed
      linarith only [observed.2,intervals.2.2.1]
  subst y
  have h : Follows low := (unique _).mpr rfl
  have t : 2 * MaxwellRay.bendScale * MaxwellRay.net light < -0.15 :=
    (identified h).2.2.2.2.2
  exact ⟨rfl,⟨low,h,rfl⟩,by linarith only [t],by linarith only [t]⟩

#print axioms byClock
#print axioms referenceTime

end LightDeflection.ClockFrequency
