import Checks.RayObserver
import LightDeflection.FrontThreshold
import LightDeflection.WorkOrder

noncomputable section
namespace LightDeflection.CommonDirection
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.RayObserver
open LightDeflection.MaxwellRay (Ray detector wave coefficientIn)
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 900000

/- One source-on tandem launch. Use the very first transverse signal as
   an alignment mark only. Do not assign its direction to the later flux. -/
def path (j : CubicSite) (s : ℝ) := lit (Modes.setup j) s

/-- Is there a transverse disturbance in either field? -/
def active (q : History) (i : CubicSite) (k : ℕ) : Prop :=
  (q (k+1)).chi i 0 ≠ 0 ∨ (q (k+1)).psi i 0 ≠ 0

theorem firstMark {s : ℝ} (h : Bath (Stage2.history s)) (j : CubicSite) (n : ℕ) :
    active (path j s) (nose j n) n ∧
    ∀ k < n, ¬ active (path j s) (nose j n) k := by
  refine ⟨(spot exampleLaunch (Real.pi/3) (tandem j) (depth j) h n _ (atDepth j n)
    (by rw [findSeed];simp [tandem])).1.signal,?_⟩
  intro k hk
  have z := packetCone exampleLaunch (Real.pi/3) (tandem j) (depth j) h k
    (nose j n) (by rw [atDepth];omega)
  exact fun a => a.elim (fun e => e z.1) (fun e => e z.2.2.1)

/-- The active input is identifiable by local data, not by a choice of
    port number. The index 14 is the result in the proof coordinates. -/
theorem onlyPort {s : ℝ} (h : Bath (Stage2.history s)) (j : CubicSite) (n : ℕ)
    (d : C19Neighbor) :
    active (path j s) (nb (nose j (n+1)) d) n ↔ d = 14 := by
  have backEq : nb (nose j (n+1)) 14 = nose j n := by
    rw [nextNose];exact reverseSite _ 17
  constructor
  · intro a
    by_contra ne
    have r := (bounds d).2.2 ne
    have z := packetCone exampleLaunch (Real.pi/3) (tandem j) (depth j) h n
      (nb (nose j (n+1)) d) (by rw [stepDepth,atDepth];omega)
    exact a.elim (fun e => e z.1) (fun e => e z.2.2.1)
  · rintro rfl
    rw [backEq];exact (firstMark h j n).1

theorem fixedSide (j : CubicSite) (n : ℕ) : lateral (nose j n) = lateral j := by
  induction n with
  | zero => rfl
  | succ n ih => rw [nextNose,leadSide,ih]

/-- The predecessor chain connects the two stations on exactly the same shot. -/
theorem traceBack (j : CubicSite) (n k : ℕ) :
    (back^[k]) (nose j (n+k)) = nose j n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc,Function.iterate_succ_apply,nextNose,
      show back (lead (nose j (n+k))) = nose j (n+k) from reverseSite _ 17,ih]

/-- At fixed range even χ alone identifies the advancing marker for
    sufficiently weak sources. No common lower amplitude is inferred. -/
theorem chiArrival (j : CubicSite) (n : ℕ) :
    ∀ᶠ s : ℝ in 𝓝 0, RadarMatch.First (path j s) (nose j n) n := by
  have initial := (RadarMatch.arrival j n).1.1
  have c : ContinuousAt (fun s : ℝ => (path j s (n+1)).chi (nose j n) 0) 0 :=
    ((packetSmooth exampleLaunch (Real.pi/3) (tandem j) (depth j) (n+1)).1
      (nose j n) 0).continuousAt
  filter_upwards [environment,c.tendsto.eventually_ne initial] with s hs a
  exact ⟨a,fun k hk e => (firstMark hs.1 j n).2 k hk (Or.inl e)⟩

/-- Express elapsed time in the receiver's own pre-arrival ticks. -/
theorem clockCount (j : CubicSite) (n : ℕ) (hn : 0 < n) :
    ∀ᶠ s : ℝ in 𝓝 0,
      RadarMatch.stamp (path j s) (nose j n) /
      Receiver.watch (path j s) (nose j n) 1 = n := by
  have clean (m : ℕ) (hm : m ≤ n) := Receiver.cleanTicks
    (ObserverAudit.stationShot j) (nose j n) m
    (by change depth j + _ ≤ _;rw [atDepth];omega)
  filter_upwards [environment,chiArrival j n,clean n le_rfl,clean 1 hn] with s hs e a b
  have pos := (hs.1.radius 0 (nose j n)).1
  rw [RadarMatch.timeOf e]
  change Receiver.durationAt (ObserverAudit.stationShot j) (nose j n) s n /
    Receiver.durationAt (ObserverAudit.stationShot j) (nose j n) s 1 = _
  rw [a,b]
  have t : 0 < Wave.tick := by change (0:ℝ) < 1/19;norm_num
  have r : 0 < rad s (nose j n) := by
    rw [← (hs.2 0 (nose j n)).1]
    linarith
  push_cast
  field_simp

/-- A local direction read from the predecessor, including the positive
    longitudinal component. Labels here only identify which port fired. -/
def moment (q : History) (i : CubicSite) (n : ℕ) (coord : C19Neighbor → ℤ) :=
  ∑ d : C19Neighbor, size (q (n+1)) (nb i d) * (-(coord d : ℝ))

theorem components {s : ℝ} (h : Bath (Stage2.history s)) (j : CubicSite) (n : ℕ) :
    0 < moment (path j s) (nose j (n+1)) n rise ∧
    moment (path j s) (nose j (n+1)) n skew = 0 := by
  let q := path j s
  let i := nose j (n+1)
  have sum (c : C19Neighbor → ℤ) :
      moment q i n c = size (q (n+1)) (nb i 14) * (-(c 14 : ℝ)) := by
    unfold moment
    apply Finset.sum_eq_single_of_mem 14 (Finset.mem_univ _)
    intro d _ ne
    have z : ¬ active q (nb i d) n := mt (onlyPort h j n d).mp ne
    unfold active at z
    push Not at z
    simp [size,z.1,z.2]
  have p : 0 < size (q (n+1)) (nb i 14) := by
    have a : active q (nb i 14) n := (onlyPort h j n 14).mpr rfl
    unfold size
    exact a.elim (fun e => add_pos_of_pos_of_nonneg (norm_pos_iff.mpr e) (norm_nonneg _))
      (fun e => add_pos_of_nonneg_of_pos (norm_nonneg _) (norm_pos_iff.mpr e))
  change 0 < moment q i n rise ∧ moment q i n skew = 0
  rw [sum,sum,show rise 14 = -2 by rfl,show skew 14 = 0 by rfl]
  norm_num
  positivity

/-- A local outward sign from the adjacent χ clocks, sampled immediately
    before the front. Both sites are at the same depth. -/
def contrast (q : History) (i : CubicSite) (n : ℕ) :=
  EntranceTiming.tickRate q (n+1) (nb i 16) -
  EntranceTiming.tickRate q (n+1) (nb i 15)

theorem sourceSide (j : CubicSite) (hj : 0 < lateral j) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ n : ℕ,
      0 < contrast (path j s) (nose j (n+1)) n := by
  have clean := EntranceTiming.beforeArrival exampleLaunch (Real.pi/3) (tandem j) (depth j)
  filter_upwards [clean.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s e hs
  intro n
  let i := nose j (n+1)
  have h : 0 < lateral i := by rw [show lateral i = lateral j from fixedSide _ _];exact hj
  have swap : mirror (lateral i) (nb i 15) = nb i 16 := by
    funext k
    fin_cases k <;> norm_num [mirror,lateral,stepAt,c19Coord] <;> ring
  have g := greenOrder h (nb i 15)
    (by norm_num [lateral,stepAt,c19Coord];omega)
  rw [swap] at g
  have quiet (d : C19Neighbor) (hd : rise d = 0) : depth j + 2*(n:ℤ) < depth (nb i d) := by
    rw [stepDepth,← rise,hd,add_zero]
    unfold i;rw [atDepth];omega
  change 0 < EntranceTiming.tickRate
    (packet exampleLaunch (Real.pi/3) (tandem j) (depth j) s) (n+1) (nb i 16) -
    EntranceTiming.tickRate (packet exampleLaunch (Real.pi/3) (tandem j) (depth j) s) (n+1) (nb i 15)
  rw [e n _ (quiet 16 rfl),e n _ (quiet 15 rfl)]
  exact sub_pos.mpr (div_lt_div_of_pos_right
    (sub_lt_sub_left (mul_lt_mul_of_pos_left g (show 0 < s from hs)) χref) (by norm_num))

/-- Raw bearing of the incoming mark. The sign convention uses the
    direction of propagation from the predecessor into the recording site. -/
def bearing (q : History) (i : CubicSite) (n : ℕ) (l d : ℝ) :=
  Real.arctan (l * moment q i n skew / (d * moment q i n rise))

theorem markDirection {s : ℝ} (h : Bath (Stage2.history s)) (j : CubicSite)
    (n : ℕ) (l d : ℝ) (hd : 0 < d) :
    0 < d * moment (path j s) (nose j (n+1)) n rise ∧
    bearing (path j s) (nose j (n+1)) n l d = 0 := by
  obtain ⟨u,v⟩ := components h j n
  exact ⟨mul_pos hd u,by simp [bearing,v]⟩

/-- Only differences of two angles registered by the same instrument
    enter. Its coordinate zero may change and its transverse labels may
    be reversed. Angles are unwrapped in the local weak-angle chart. -/
def compareLocal (tickDifference signal mark : ℝ) :=
  if tickDifference > 0 then signal - mark else mark - signal

def readLocal (swapped : Bool) (zero c signal mark : ℝ) :=
  if swapped then compareLocal (-c) (zero - signal) (zero - mark)
  else compareLocal c (zero + signal) (zero + mark)

theorem cancel (swapped : Bool) (zero c signal mark : ℝ) (hc : 0 < c) :
    readLocal swapped zero c signal mark = signal - mark := by
  cases swapped <;> simp [readLocal,compareLocal,hc,not_lt.mpr (neg_nonpos.mpr hc.le)]

/-- A station on the recorded line, using its own two calibrated rulers. -/
def here (A : Station) (j : CubicSite) (n : ℕ) : Station :=
  { A with site := nose j (n+1) }

def align (j : CubicSite) (n : ℕ) (A : Station) (swapped : Bool) (zero s signal : ℝ) :=
  let i := nose j (n+1)
  let q := path j s
  readLocal swapped zero (contrast q i n) signal
    (bearing q i n (unitAt (here A j n) true s) (unitAt (here A j n) false s))

theorem calibrated (j : CubicSite) (hj : 0 < lateral j) (n : ℕ) (A : Station) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ swapped zero signal,
      align j n A swapped zero s signal = signal := by
  let T := here A j n
  have e := (unitRate T false).continuousAt.eventually
    (lt_mem_nhds (show 0 < unitAt T false 0 by rw [unitBase];norm_num))
  filter_upwards [environment.filter_mono nhdsWithin_le_nhds,sourceSide j hj,
    e.filter_mono nhdsWithin_le_nhds] with s h c d
  intro swapped zero signal
  unfold align
  dsimp only
  rw [cancel _ _ _ _ _ (c n),
    (markDirection h.1 j n (unitAt T true s) (unitAt T false s) d).2,sub_zero]

/-- Exact-threshold qualification. A fixed nonzero fractional threshold
    misses this reference sufficiently far downstream. -/
theorem threshold (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (j : CubicSite) (s : ℝ), Bath (Stage2.history s) →
      size (path j s (n+1)) (nose j n) < δ * |exampleLaunch.amp| := by
  filter_upwards [EntranceTiming.lateDetection δ hd] with n h
  intro j s hs
  by_contra! bad
  exact (lt_irrefl n) (h exampleLaunch (Real.pi/3) (tandem j) (depth j) s hs (nose j n)
    (atDepth j n) (by rw [findSeed];simp [tandem]) n bad)

/-- Independent angular zeroes and handedness. The same local axes are
    used to read the early mark and the signal of interest. -/
structure Instrument where
  scale : Station
  flip : Bool
  zero : ℝ → ℝ

def corrected (j : CubicSite) (n m : ℕ) (A B : Instrument)
    (u v : ℝ → ℝ) (s : ℝ) :=
  align j n A.scale A.flip (A.zero s) s (u s) -
  align j m B.scale B.flip (B.zero s) s (v s)

/-- No clock asymmetry is required in the zero-source control. It has
    zero turn. Use only the right-hand limit for the physical source. -/
theorem readRate (j : CubicSite) (hj : 0 < lateral j) (n m : ℕ) (A B : Instrument)
    (u v : ℝ → ℝ) (t : ℝ) (h : HasDerivAt (fun s => u s - v s) t 0)
    (straight : u 0 - v 0 = 0) :
    Tendsto (fun s => corrected j n m A B u v s / s) (𝓝[>] 0) (𝓝 t) := by
  apply h.tendsto_slope_zero_right.congr'
  filter_upwards [calibrated j hj n A.scale,calibrated j hj m B.scale] with s a b
  simp only [corrected,a,b,zero_add,straight,sub_zero,smul_eq_mul,div_eq_inv_mul]

def rayRead (j : CubicSite) (n m : ℕ) (A B : Instrument)
    (F : ℝ → ℝ → ℝ) (L b s : ℝ) :=
  b/mu * corrected j n m A B
    (RayObserver.direction (here A.scale j n) F L b (-L))
    (RayObserver.direction (here B.scale j m) F L b L) s

theorem rayRate (j : CubicSite) (hj : 0 < lateral j) (n m : ℕ)
    (A B : Instrument) (F : ℝ → ℝ → ℝ) (L b : ℝ) :
    Tendsto (fun s => rayRead j n m A B F L b s / s) (𝓝[>] 0)
      (𝓝 (deriv (observed (here A.scale j n) (here B.scale j m) F L b) 0)) := by
  have h := turnRate (here A.scale j n) (here B.scale j m) F L b
  have z : observed (here A.scale j n) (here B.scale j m) F L b 0 = 0 := by
    simp [observed,RayObserver.direction,tiltAt,MaxwellRay.tangent,MaxwellRay.side]
  rw [h.deriv]
  apply h.tendsto_slope_zero_right.congr'
  filter_upwards [calibrated j hj n A.scale,calibrated j hj m B.scale] with s a c
  simp only [zero_add,z,sub_zero,smul_eq_mul]
  simp only [rayRead,corrected,a,c,div_eq_inv_mul,observed]

/-- Source-off reciprocal calibration locates the two marks at equal
    signed depths about the closest approach, in the same units as b. -/
def origin (r k L : ℕ) := RadarMatch.start r (k+1+L)
def span (k L : ℕ) := k + 2*L
def range (n : ℕ) := RadarMatch.range false n 0 0

theorem geometry (r k L : ℕ) :
    let j := origin r k L
    let a := nose j (k+1)
    let b := nose j (span k L+1)
    (back^[2*L]) b = a ∧
    RadarMatch.transverse (lateral a) = range r ∧
    RadarMatch.transverse (lateral b) = range r ∧
    RadarMatch.pitch false * (depth a:ℝ) = -range L ∧
    RadarMatch.pitch false * (depth b:ℝ) = range L := by
  intro j a b
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold b span
    rw [show k+2*L+1 = (k+1)+2*L by omega,traceBack]
  all_goals
    simp only [a,b,j,origin,span,RadarMatch.transverse,fixedSide,atDepth,
      RadarMatch.startSide,RadarMatch.startDepth,RadarMatch.pitchEq,range,RadarMatch.reciprocal]
    push_cast
    ring

theorem rangePos {n : ℕ} (hn : 0 < n) : 0 < range n := by
  rw [range,RadarMatch.reciprocal]
  exact mul_pos (by positivity) Receiver.firstGapPos

theorem aim {r : ℕ} (hr : 0 < r) (k L : ℕ) : 0 < lateral (origin r k L) := by
  rw [origin,RadarMatch.startSide];omega

/-- A fresh reference on each finite source-on flight. No transmitted
    energy fraction or angle is assigned to the marker itself. -/
theorem outward {r L : ℕ} (hr : 0 < r) (hl : 0 < L) (k : ℕ) (A B : Instrument) :
    let j := origin r k L
    let obs := rayRead j k (span k L) A B (wave (range L)) (range L) (range r)
    Tendsto (fun s => obs s / s) (𝓝[>] 0)
      (𝓝 (coefficientIn * (range L / dist (range r) (range L)))) ∧
    ∀ᶠ s : ℝ in 𝓝[>] 0, obs s < 0 := by
  intro j obs
  have h := rayRate j (aim hr k L) k (span k L) A B (wave (range L)) (range L) (range r)
  have g := finiteSign (here A.scale j k) (here B.scale j (span k L)) (rangePos hl) (rangePos hr)
  refine ⟨g.1 ▸ h,?_⟩
  filter_upwards [h.eventually (gt_mem_nhds g.2),self_mem_nhdsWithin] with s hs p
  change obs s / s < 0 at hs
  rw [div_eq_inv_mul] at hs
  exact neg_of_mul_neg_right hs (inv_nonneg.mpr (show 0 < s from p).le)

/-- Recalibrate for every finite baseline before moving the endpoints out.
    This is an ideal zero-threshold limit, not uniform detectability. -/
theorem distantSign {r : ℕ} (hr : 0 < r) (k : ℕ) (A B : ℕ → Instrument)
    {F : ℝ → ℝ → ℝ → ℝ} (h : ∀ L, Ray (F L) L) :
    Tendsto (fun L : ℕ => limUnder (𝓝[>] (0:ℝ)) (fun s =>
      rayRead (origin r k L) k (span k L) (A L) (B L)
        (F (range L)) (range L) (range r) s / s)) atTop (𝓝 coefficientIn) ∧
    coefficientIn < 0 := by
  have far : Tendsto range atTop atTop := by
    apply ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop Receiver.firstGapPos).congr
    intro n
    rw [range,RadarMatch.reciprocal,mul_comm]
  refine ⟨((MaxwellRay.rayLimit h (rangePos hr)).comp far).congr ?_,MaxwellRay.sign⟩
  intro L
  have e := rayRate _ (aim hr k L) k (span k L) (A L) (B L)
    (F (range L)) (range L) (range r)
  rw [e.limUnder_eq,(turnRate _ _ _ _ _).deriv]
  rfl

/-- In the actual four-plane experiment, referencing the two measured
    headings to the same run's marks preserves the native turn. No
    identification of the later energy with the single ray is made. -/
theorem fourPlanes (f : PulseFlyby.Flight) (N : ℕ) (ok : PulseFlyby.measurable f N)
    (j : CubicSite) (launch : f.run = Modes.setup j) (hj : f.b = lateral j)
    (n m : ℕ) (A B : Instrument) :
    let u := ObserverAudit.heading (PulseFlyby.shot f N) (PulseFlyby.initial f N ok)
      RadarMatch.latScale RadarMatch.invScale
    let v := ObserverAudit.heading (PulseFlyby.shot f N) (PulseFlyby.finalSpan f N ok)
      RadarMatch.latScale RadarMatch.invScale
    (∀ s, path j s = lit f.run s) ∧
    Tendsto (fun s => corrected j n m A B u v s / s) (𝓝[>] 0) (𝓝 (PulseFlyby.turn f N)) := by
  intro u v
  refine ⟨fun s => by rw [launch];rfl,?_⟩
  have h := ObserverAudit.angleRate f N ok RadarMatch.latScale RadarMatch.invScale
    RadarMatch.invScale (RadarMatch.calibrated _ _) (RadarMatch.calibrated _ _)
  apply readRate j (hj ▸ f.side) n m A B u v _ h
  simp [u,v,ObserverAudit.heading,Joint.centerZero]

#print axioms firstMark
#print axioms onlyPort
#print axioms clockCount
#print axioms sourceSide
#print axioms markDirection
#print axioms calibrated
#print axioms geometry
#print axioms outward
#print axioms distantSign
#print axioms fourPlanes
#print axioms threshold

/-- The marker can be located within a finite receiver plane without
    being told which of its sites is the nose. A transverse χ reading alone
    suffices. This bound depends on the chosen length of the experiment. -/
def visible (j : CubicSite) (s δ : ℝ) (k : ℕ) (i : CubicSite) :=
  δ < ‖(path j s (k+1)).chi i 0‖

theorem finiteFloor (j : CubicSite) (N : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ s : ℝ in 𝓝 0, ∀ n ≤ N, visible j s δ n (nose j n) := by
  have one (n : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ s : ℝ in 𝓝 0, visible j s δ n (nose j n) := by
    let f := fun s => (path j s (n+1)).chi (nose j n) 0
    have p : 0 < ‖f 0‖ := norm_pos_iff.mpr (RadarMatch.arrival j n).1.1
    have c : ContinuousAt f 0 :=
      ((packetSmooth exampleLaunch (Real.pi/3) (tandem j) (depth j) (n+1)).1
        (nose j n) 0).continuousAt
    exact ⟨‖f 0‖/2,half_pos p,c.norm.eventually (lt_mem_nhds (half_lt_self p))⟩
  induction N with
  | zero =>
    obtain ⟨d,p,h⟩ := one 0
    exact ⟨d,p,by simpa using h⟩
  | succ N ih =>
    obtain ⟨d,p,h⟩ := ih
    obtain ⟨e,q,g⟩ := one (N+1)
    refine ⟨min d e,lt_min p q,?_⟩
    filter_upwards [h,g] with s hs gs
    intro n hn
    rcases Nat.eq_or_lt_of_le hn with rfl | l
    · exact lt_of_le_of_lt (min_le_right _ _) gs
    · exact lt_of_le_of_lt (min_le_left _ _) (hs n (by omega))

theorem locate (j : CubicSite) (N : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ s : ℝ in 𝓝 0, ∀ n ≤ N, ∀ i : CubicSite,
      depth i = depth j + 2*(n:ℤ) → ∀ k ≤ n,
        (visible j s δ k i ↔ k = n ∧ i = nose j n) := by
  obtain ⟨δ,p,e⟩ := finiteFloor j N
  refine ⟨δ,p,?_⟩
  filter_upwards [environment,e] with s h w
  intro n hn i hi k hk
  constructor
  · intro a
    have ne : (path j s (k+1)).chi i 0 ≠ 0 := norm_pos_iff.mp (lt_trans p a)
    have eq : k = n := by
      by_contra bad
      exact ne (packetCone exampleLaunch (Real.pi/3) (tandem j) (depth j)
        h.1 k i (by omega)).1
    subst k
    refine ⟨rfl,?_⟩
    by_contra bad
    exact ne (Modes.crestOnly j s n (show Modes.tipCut j n ≤ depth i from hi.ge) bad)
  · rintro ⟨rfl,rfl⟩
    exact w _ hn

#print axioms locate

/-- A plane between adjoining layers need not contain a marker. Select
    the unique reference link crossing the cut, including odd cuts. -/
def crosses (j : CubicSite) (t : ℤ) (n : ℕ) :=
  depth (nose j n) < t ∧ t ≤ depth (nose j (n+1))

def indexAt (j : CubicSite) (t : ℤ) := (t - depth j - 1).toNat / 2

theorem crossing (j : CubicSite) (t : ℤ) (ht : depth j < t) (n : ℕ) :
    crosses j t n ↔ n = indexAt j t := by
  unfold crosses indexAt
  rw [atDepth,atDepth]
  omega

/-- Choose the marks at the inner incoming and outgoing planes of the
    supplied flight. No new launch or assumed ray speed enters. -/
theorem registered (f : PulseFlyby.Flight) (N : ℕ) (ok : PulseFlyby.measurable f N)
    (j : CubicSite) (launch : f.run = Modes.setup j) (hj : f.b = lateral j)
    (upstream : depth j < f.a) (A B : Instrument) :
    let n := indexAt j f.c
    let m := indexAt j f.d
    let u := ObserverAudit.heading (PulseFlyby.shot f N) (PulseFlyby.initial f N ok)
      RadarMatch.latScale RadarMatch.invScale
    let v := ObserverAudit.heading (PulseFlyby.shot f N) (PulseFlyby.finalSpan f N ok)
      RadarMatch.latScale RadarMatch.invScale
    crosses j f.c n ∧ crosses j f.d m ∧ n < m ∧
    (back^[m-n]) (nose j (m+1)) = nose j (n+1) ∧
    Tendsto (fun s => corrected j n m A B u v s / s) (𝓝[>] 0) (𝓝 (PulseFlyby.turn f N)) := by
  intro n m u v
  have hc := upstream.trans f.incoming
  have c := f.before
  have d := f.after
  have nc := (crossing j f.c hc n).mpr rfl
  have md := (crossing j f.d (by omega) m).mpr rfl
  have lt : n < m := by
    have a := nc.1
    have b := md.2
    rw [atDepth] at a b
    omega
  refine ⟨nc,md,lt,?_,(fourPlanes f N ok j launch hj n m A B).2⟩
  rw [show m+1 = n+1+(m-n) by omega,traceBack]

#print axioms registered

end LightDeflection.CommonDirection
