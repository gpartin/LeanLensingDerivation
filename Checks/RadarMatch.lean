import Checks.ObserverAudit
import Checks.RefinedFlight
import LightDeflection.TipDominance

noncomputable section
namespace LightDeflection.RadarMatch
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.PulseFlyby (Flight)
open LightDeflection.ObserverAudit (stationShot)
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 800000

/-- Timestamp the first nonzero transverse χ sample relative to layer one.
The event index is inferred from the signal. -/
def Hit (q : History) (i : CubicSite) (k : ℕ) : Prop := (q (k+1)).chi i 0 ≠ 0

open Classical in
def stamp (q : History) (i : CubicSite) :=
  if h : ∃ k, Hit q i k then Receiver.watch q i (Nat.find h) else 0

def First (q : History) (i : CubicSite) (k : ℕ) : Prop :=
  Hit q i k ∧ ∀ m < k, ¬Hit q i m

theorem timeOf {q : History} {i : CubicSite} {k : ℕ} (h : First q i k) :
    stamp q i = Receiver.watch q i k := by
  classical
  have e : ∃ m, Hit q i m := ⟨k,h.1⟩
  have eq : Nat.find e = k := le_antisymm (Nat.find_min' e h.1)
    (le_of_not_gt fun lt => h.2 _ lt (Nat.find_spec e))
  rw [stamp,dite_eq_left e,eq]

def beamRun (j : CubicSite) := lit (Modes.setup j) 0

theorem arrival (j : CubicSite) (k : ℕ) :
    First (beamRun j) (nose j k) k ∧
    stamp (beamRun j) (nose j k) = (k:ℝ) * Receiver.firstGap := by
  have a : First (beamRun j) (nose j k) k := by
    refine ⟨Complex.normSq_pos.mp (Receiver.frontNonzero (stationShot j) k),?_⟩
    intro m hm hit
    have z := packetCone exampleLaunch (Real.pi/3) (tandem j) (depth j)
      environment.self_of_nhds.1 m (nose j k) (by rw [atDepth]; omega)
    exact hit z.1
  exact ⟨a,(timeOf a).trans (Receiver.onsetTime (stationShot j) k)⟩

/-- A ranging signal on the reference background and its spatial inverse.
The tilted copies probe the other diagonal on the same background. -/
def along (side : Bool) (q : History) : History :=
  if side then Ranging.turn ∘ q else q

def endpoint (side : Bool) (r : ℕ) : CubicSite :=
  if side then Ranging.reflectAxis (nose 0 r) else nose 0 r

def send (side : Bool) := along side (beamRun 0)
def reply (side : Bool) (r : ℕ) := along side (backwards r (beamRun 0))

theorem freePair (side : Bool) (r : ℕ) :
    Stage1.FreelyEvolves Wave.tick (send side) ∧
    Stage1.FreelyEvolves Wave.tick (reply side r) := by
  have a : Stage1.FreelyEvolves Wave.tick (beamRun 0) := launched _ _ _ _ _
  have b := reversedFree r a
  cases side
  · exact ⟨a,b⟩
  · exact ⟨Ranging.lateralFree a,Ranging.lateralFree b⟩

theorem axisStamp (side : Bool) (q : History) (r : ℕ) :
    stamp (along side q) (endpoint side r) = stamp q (nose 0 r) := by
  cases side
  · rfl
  · have eq : ∀ i, stamp (Ranging.turn ∘ q) i = stamp q (Ranging.reflectAxis i) :=
      fun _ => rfl
    simp only [along,endpoint,ite_true,eq,Ranging.axisTwice]

theorem reversedStamp (q : History) (r : ℕ) (i : CubicSite) :
    stamp (backwards r q) i = stamp q (invertAt r i) := rfl

/-- Average opposite travel times. Independent clock origins u,v. -/
def range (side : Bool) (r : ℕ) (u v : ℝ) :=
  let y := endpoint side r
  let x := endpoint side 0
  ((stamp (send side) y + v - (stamp (send side) x + u)) +
    (stamp (reply side r) x + u - (stamp (reply side r) y + v))) / 2

theorem reciprocal (side : Bool) (r : ℕ) (u v : ℝ) :
    range side r u v = (r:ℝ) * Receiver.firstGap := by
  have z : invertAt r (nose 0 0) = nose 0 r := by
    rw [Receiver.onAxis, Receiver.onAxis]
    funext k
    fin_cases k <;> simp [invertAt]
  have e : invertAt r (nose 0 r) = nose 0 0 := by
    rw [Receiver.onAxis, Receiver.onAxis]
    funext k
    fin_cases k <;> simp [invertAt]
  simp only [range,send,reply,axisStamp,reversedStamp,z,e,(arrival 0 r).2,
    (arrival 0 0).2,Nat.cast_zero]
  ring

theorem detected (side : Bool) (r : ℕ) :
    endpoint side 0 = 0 ∧
    First (send side) 0 0 ∧ First (send side) (endpoint side r) r ∧
    First (reply side r) (endpoint side r) 0 ∧ First (reply side r) 0 r := by
  have turnFirst (q : History) (m n : ℕ) :
      First (along side q) (endpoint side m) n ↔ First q (nose 0 m) n := by
    cases side
    · rfl
    · change First q (Ranging.reflectAxis (Ranging.reflectAxis (nose 0 m))) n ↔ _
      rw [Ranging.axisTwice]
  have z : endpoint side 0 = 0 := by
    cases side <;> funext k <;> fin_cases k <;>
      simp [endpoint,Receiver.onAxis,Ranging.reflectAxis]
  have hi : invertAt r (nose 0 0) = nose 0 r := by
    rw [Receiver.onAxis, Receiver.onAxis]
    funext k
    fin_cases k <;> simp [invertAt]
  have lo : invertAt r (nose 0 r) = nose 0 0 := by
    rw [Receiver.onAxis, Receiver.onAxis]
    funext k
    fin_cases k <;> simp [invertAt]
  refine ⟨z,?_,(turnFirst _ _ _).mpr (arrival 0 r).1,?_,?_⟩
  · rw [← z]
    exact (turnFirst _ _ _).mpr (arrival 0 0).1
  · apply (turnFirst _ _ _).mpr
    change First (beamRun 0) (invertAt r (nose 0 r)) 0
    rw [lo]
    exact (arrival 0 0).1
  · rw [← z]
    apply (turnFirst _ _ _).mpr
    change First (beamRun 0) (invertAt r (nose 0 0)) r
    rw [hi]
    exact (arrival 0 r).1

/-- One measured interval per unit change of a diagonal label. -/
def pitch (side : Bool) := range side 1 0 0 / 2

theorem pitchEq (side : Bool) : pitch side = Receiver.firstGap / 2 := by
  simp [pitch, reciprocal]

theorem pitchPos (side : Bool) : 0 < pitch side := by
  rw [pitchEq]
  exact half_pos Receiver.firstGapPos

def transverse (t : ℤ) := pitch true * (t:ℝ)
def forwardPos (t : ℤ) := pitch false * ((t:ℝ) - 1/2)

/-- The measured ordinate of a signed center on the symmetric reference. -/
def ordinate (f : Flight) (N : ℕ) (t : ℤ) :=
  pitch true * ((f.b:ℝ) + Joint.centerAt (PulseFlyby.shot f N) t 0)

def incomingAt (f : Flight) (N : ℕ) (x : ℝ) :=
  ordinate f N f.a + (x - forwardPos f.a) *
    ((ordinate f N f.c - ordinate f N f.a) / (forwardPos f.c - forwardPos f.a))

theorem incomingLine (f : Flight) (N : ℕ)
    (ok : ∀ t, t = f.a ∨ t = f.c → 0 < PulseFlyby.energy f N t) :
    0 < PulseFlyby.energy f N f.a ∧ 0 < PulseFlyby.energy f N f.c ∧
    0 < forwardPos f.c - forwardPos f.a ∧
    ∀ x, incomingAt f N x = transverse f.b := by
  refine ⟨ok _ (.inl rfl),ok _ (.inr rfl),?_,?_⟩
  · apply sub_pos.mpr
    unfold forwardPos
    apply mul_lt_mul_of_pos_left _ (pitchPos false)
    have h : (f.a:ℝ) < (f.c:ℝ) := by exact_mod_cast f.incoming
    linarith
  · intro x
    simp [incomingAt,ordinate,Joint.centerZero,transverse]

/-- The clock is on the transverse ranging diagonal. -/
def clock (r : ℕ) := endpoint true r

theorem coords (r : ℕ) : clock r = ![0,(r:ℤ),-(r:ℤ)] := by
  simp [clock,endpoint,Receiver.onAxis,Ranging.reflectAxis]

theorem clockDepth (r : ℕ) : depth (clock r) = 0 := by simp [coords,depth]
theorem clockSide (r : ℕ) : lateral (clock r) = 2 * (r:ℤ) := by
  simp [coords,lateral,two_mul]

/-- L steps upstream of the clock. r and L are independent. -/
def start (r L : ℕ) : CubicSite := ![0,(r:ℤ)-L,-(r:ℤ)-L]

theorem startSide (r L : ℕ) : lateral (start r L) = 2*(r:ℤ) := by
  simp [lateral,start]; ring

theorem startDepth (r L : ℕ) : depth (start r L) = -2*(L:ℤ) := by
  simp [depth,start]; ring

theorem noseAt (r L : ℕ) : nose (start r L) L = clock r := by
  have u (n : ℕ) : nose (start r L) n = ![0,(r:ℤ)-L+n,-(r:ℤ)-L+n] := by
    induction n with
    | zero => simp [nose,start]
    | succ n h =>
      rw [nextNose,h,lead]
      funext k
      rw [stepAt]
      fin_cases k <;> simp [c19Coord] <;> ring
  simp [u,coords]

theorem clockRange (r : ℕ) (u v : ℝ) :
    range true r u v = transverse (lateral (clock r)) := by
  rw [reciprocal,transverse,clockSide,pitchEq]
  push_cast
  ring

/-- For each finite geometry the weak source cannot change the first
arrival layer near zero. The flight clock can use the arrival event itself. -/
theorem liveArrival (r L : ℕ) :
    ∀ᶠ s : ℝ in 𝓝 0, First (lit (Modes.setup (start r L)) s) (clock r) L := by
  have initial := (arrival (start r L) L).1.1
  rw [noseAt] at initial
  have c : ContinuousAt
      (fun s : ℝ => (lit (Modes.setup (start r L)) s (L+1)).chi (clock r) 0) 0 :=
    ((packetSmooth exampleLaunch (Real.pi/3) (tandem (start r L))
      (depth (start r L)) (L+1)).1 (clock r) 0).continuousAt
  filter_upwards [environment,c.tendsto.eventually_ne initial] with s hs hit
  refine ⟨hit,?_⟩
  intro k hk e
  exact e (packetCone exampleLaunch (Real.pi/3) (tandem (start r L)) (depth (start r L))
    hs.1 k (clock r) (by rw [startDepth,clockDepth]; omega)).1

def deficit (f : Flight) (r : ℕ) (s : ℝ) :=
  1 - stamp (lit f.run s) (clock r) / stamp (lit f.run 0) (clock r)

theorem eventClock (f : Flight) (r L : ℕ) (launch : f.run = Modes.setup (start r L))
    (hL : 0 < L) :
    ∀ᶠ s : ℝ in 𝓝 0,
      First (lit f.run s) (clock r) L ∧
      deficit f r s = 1 - ObserverAudit.elapsed f (clock r) L s ∧
      deficit f r s = relativeDent s 0 (clock r) := by
  have e : ∀ᶠ s : ℝ in 𝓝 0, First (lit f.run s) (clock r) L := by
    rw [launch]
    exact liveArrival r L
  have w : ∀ᶠ s : ℝ in 𝓝 0, ObserverAudit.elapsed f (clock r) L s =
      1 - relativeDent s 0 (clock r) := by
    unfold ObserverAudit.elapsed
    rw [launch]
    exact Receiver.clockRatio (stationShot (start r L)) _ hL
      (by change depth (start r L) + _ ≤ _; rw [startDepth,clockDepth]; omega)
  filter_upwards [e,w] with s hs hw
  have z : deficit f r s = 1 - ObserverAudit.elapsed f (clock r) L s := by
    rw [deficit,timeOf hs,timeOf e.self_of_nhds]
    rfl
  exact ⟨hs,z,by rw [z,hw,sub_sub_cancel]⟩

/-- Reference straight line inferred from two incoming centers. This
does not equate the perturbed trajectory with the zero-source line. -/
theorem sameDistance (f : Flight) (r L N : ℕ)
    (launch : f.run = Modes.setup (start r L)) (hb : f.b = lateral (start r L))
    (ok : ∀ t, t = f.a ∨ t = f.c → 0 < PulseFlyby.energy f N t) (u v : ℝ) :
    First (lit f.run 0) (clock r) L ∧ 0 < range true r u v ∧
    incomingAt f N 0 = range true r u v ∧
    ∀ x : ℝ, range true r u v ^ 2 ≤ x^2 + incomingAt f N x ^ 2 := by
  have h := (incomingLine f N ok).2.2.2
  have e : range true r u v = transverse f.b := by
    rw [clockRange,hb,startSide,clockSide]
  have p := mul_pos (pitchPos true) (show 0 < (f.b:ℝ) by exact_mod_cast f.side)
  refine ⟨?_,e.symm ▸ p,(h 0).trans e.symm,fun x => ?_⟩
  · rw [launch,← noseAt r L]
    exact (arrival _ _).1
  · rw [h,e]
    exact le_add_of_nonneg_left (sq_nonneg x)

/-- The unit change from the point profile's Euclidean parameter to
reference clock units on this diagonal follows from the ranging data. -/
def conversion := range true 1 0 0 / Real.sqrt 2

theorem conversionPos : 0 < conversion := by
  rw [conversion,reciprocal,Nat.cast_one,one_mul]
  exact div_pos Receiver.firstGapPos (by positivity)

theorem radial (r : ℕ) : latticeRadius (clock r) = (r:ℝ)*Real.sqrt 2 := by
  have eq : latticeRadius (clock r)^2 = ((r:ℝ)*Real.sqrt 2)^2 := by
    rw [PulseDistance.normSq, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    simp [coords]
    ring
  nlinarith [lattice_radius_nonnegative (clock r),
    show 0 ≤ (r:ℝ) * Real.sqrt 2 by positivity]

theorem profileUnits (r : ℕ) (u v : ℝ) :
    range true r u v = conversion * latticeRadius (clock r) := by
  rw [conversion,reciprocal,reciprocal,radial,Nat.cast_one,one_mul]
  have ne : Real.sqrt 2 ≠ 0 := by positivity
  field_simp

def latScale (_ : ℤ) (_ : ℝ) := pitch true
def invScale (_ : ℝ) := (pitch false)⁻¹

theorem calibrated (x : Joint.Shot) (span : Joint.Span x) :
    ObserverAudit.Matched x span latScale invScale := by
  have eq : (pitch false)⁻¹ * pitch true = 1 := by
    rw [show pitch true = pitch false by rw [pitchEq,pitchEq]]
    exact inv_mul_cancel₀ (pitchPos false).ne'
  exact ⟨differentiableAt_const _,differentiableAt_const _,differentiableAt_const _,eq,eq⟩

theorem observed (f : Flight) (r L N : ℕ)
    (launch : f.run = Modes.setup (start r L)) (hL : 0 < L)
    (ok : PulseFlyby.measurable f N) (a : ℝ) (ha : 0 < a)
    (live : 0 < ObserverAudit.slowing f (clock r) L a) :
    Tendsto (fun s => ObserverAudit.angle f N ok latScale invScale invScale s /
      deficit f r s) (𝓝[≠] 0)
      (𝓝 ((PulseFlyby.turn f N / a) / ObserverAudit.slowing f (clock r) L a)) := by
  have p := ObserverAudit.normalizedReading f N ok latScale invScale invScale
    (calibrated _ _) (calibrated _ _) _ _ launch L hL
    (by rw [startDepth,clockDepth]; omega) a ha live
  apply p.congr'
  filter_upwards [(eventClock f r L launch hL).filter_mono nhdsWithin_le_nhds] with s hs
  rw [hs.2.1]

/-- The centered, site-aligned case of the existing flight.
The flight and its receiver locations are supplied, never replaced. -/
structure Aligned where
  f : Flight
  r : ℕ
  L : ℕ
  upstream : 0 < L
  launch : f.run = Modes.setup (start r L)
  side : f.b = lateral (start r L)

namespace Aligned
open LightDeflection.RefinedFlight
variable (p : Aligned)

def record := flight p.f (start p.r p.L) p.side
def radius (k : ℕ) := mulN k * p.r
def travel (k : ℕ) := mulN k * p.L
def station (k : ℕ) := clock (p.radius k)

theorem original : p.record 0 = p.f := origin _ _ _ p.launch

theorem offsetPos : 0 < p.r := by
  have h := p.f.side
  rw [p.side,startSide] at h
  omega

theorem timePos (k : ℕ) : 0 < p.travel k :=
  Nat.mul_pos (by unfold mulN; omega) p.upstream

theorem position (k : ℕ) :
    site (start p.r p.L) k = start (p.radius k) (p.travel k) := by
  funext i
  fin_cases i <;> simp [site,start,radius,travel,mul_sub]

theorem identical (k : ℕ) :
    (p.record k).run = Modes.setup (start (p.radius k) (p.travel k)) ∧
    (p.record k).b = lateral (start (p.radius k) (p.travel k)) := by
  rw [← p.position k]
  exact ⟨rfl,rfl⟩

theorem stationEq (k : ℕ) : p.station k = site (clock p.r) k := by
  funext i
  fin_cases i <;> simp [station,coords,site,radius]

/-- Exact same measured impact at every refinement, for all clock offsets.
The positive readings are required only to interpret the two centers. -/
theorem preserved (k N : ℕ) (u v : ℝ)
    (ok : ∀ t, t = (p.record k).a ∨ t = (p.record k).c →
      0 < PulseFlyby.energy (p.record k) N t) :
    First (lit (p.record k).run 0) (p.station k) (p.travel k) ∧
    mesh k * incomingAt (p.record k) N 0 = mesh k * range true (p.radius k) u v ∧
    mesh k * range true (p.radius k) u v = range true p.r 0 0 := by
  obtain ⟨a,b⟩ := p.identical k
  have d := sameDistance _ _ _ N a b ok u v
  refine ⟨d.1, congrArg (mesh k * ·) d.2.2.1,?_⟩
  rw [reciprocal,reciprocal,radius,Nat.cast_mul,← mul_assoc,← mul_assoc,meshMul,one_mul]

theorem profilePos : 0 < latticeRadius (clock p.r) := by
  rw [radial]
  have := p.offsetPos
  positivity

theorem calibration :
    Tendsto (fun k => ObserverAudit.slowing (p.record k) (p.station k)
      (p.travel k) (mesh k)) atTop (𝓝 (mu / latticeRadius (clock p.r))) := by
  apply ObserverAudit.clockLimit p.record (fun k => start (p.radius k) (p.travel k))
    p.station (fun k => (p.identical k).1) p.travel mesh meshPos
      (fine.mono_right nhdsWithin_le_nhds) p.profilePos
  · simp_rw [p.stationEq, fixedRadius]
    exact tendsto_const_nhds
  · exact Eventually.of_forall fun k => ⟨p.timePos k, by
      rw [station,startDepth,clockDepth]; omega⟩

/-- Convert the profile amplitude and distance together into measured units. -/
theorem measuredCalibration :
    Tendsto (fun k => ObserverAudit.slowing (p.record k) (p.station k)
      (p.travel k) (mesh k)) atTop (𝓝 ((conversion * mu) / range true p.r 0 0)) := by
  rw [profileUnits,mul_div_mul_left _ _ conversionPos.ne']
  exact p.calibration

/-- Source-on timestamps and calibrated headings on exactly the same flight.
No assumption of a positive clock derivative at each resolution. -/
theorem readout (N : ℕ → ℕ) :
    ∀ᶠ k in atTop, ∀ ok : PulseFlyby.measurable (p.record k) (N k),
    Tendsto (fun s => ObserverAudit.angle (p.record k) (N k) ok latScale invScale invScale s /
      deficit (p.record k) (p.radius k) s) (𝓝[≠] 0)
      (𝓝 ((PulseFlyby.turn (p.record k) (N k) / mesh k) /
        ObserverAudit.slowing (p.record k) (p.station k) (p.travel k) (mesh k))) := by
  filter_upwards [p.calibration.eventually (lt_mem_nhds (div_pos mu_pos p.profilePos))] with k hk
  intro ok
  exact observed _ _ _ _ (p.identical k).1 (p.timePos k) ok _ (meshPos k) hk

theorem comparison (N : ℕ → ℕ) (C : ℝ) :
    Tendsto (fun k => (PulseFlyby.turn (p.record k) (N k) / mesh k) /
      ObserverAudit.slowing (p.record k) (p.station k) (p.travel k) (mesh k))
      atTop (𝓝 C) ↔
    Tendsto (fun k => range true p.r 0 0 * (PulseFlyby.turn (p.record k) (N k) / mesh k))
      atTop (𝓝 (C * (conversion * mu))) := by
  rw [ObserverAudit.clockTest p.record N p.station p.travel mesh p.profilePos p.calibration,
    profileUnits]
  constructor
  · intro h
    simpa only [← mul_assoc, mul_comm C conversion] using h.const_mul conversion
  · intro h
    have e := h.const_mul conversion⁻¹
    simp only [← mul_assoc,inv_mul_cancel₀ conversionPos.ne',one_mul] at e
    rwa [show conversion⁻¹ * C * conversion * mu = C * mu by
      have := conversionPos; field_simp] at e

end Aligned

/-- If the center does not meet a lattice site at depth zero, take the
next station outward. There is no choice based on the deflection. -/
def outer (f : Flight) := (f.b.toNat + 1) / 2

theorem bracket (f : Flight) (u v : ℝ) :
    0 < outer f ∧ transverse f.b ≤ range true (outer f) u v ∧
    range true (outer f) u v ≤ transverse f.b + pitch true := by
  have h := f.side
  have a : f.b ≤ 2 * (outer f:ℤ) := by unfold outer; omega
  have b : 2 * (outer f:ℤ) ≤ f.b + 1 := by unfold outer; omega
  rw [clockRange,clockSide,transverse,transverse]
  refine ⟨by unfold outer; omega,mul_le_mul_of_nonneg_left (by exact_mod_cast a)
    (pitchPos _).le,?_⟩
  have k := mul_le_mul_of_nonneg_left (show ((2 * (outer f:ℤ):ℤ):ℝ) ≤ (f.b:ℝ)+1 by
    exact_mod_cast b) (pitchPos true).le
  simpa [mul_add] using k

open RefinedFlight (flight site mesh mulN meshPos)

theorem roundedRange (f : Flight) (j : CubicSite) (b : f.b = lateral j) (u v : ℕ → ℝ) :
    Tendsto (fun k => mesh k * range true (outer (flight f j b k)) (u k) (v k))
      atTop (𝓝 (transverse f.b)) := by
  have a (k) : mesh k * transverse (flight f j b k).b = transverse f.b := by
    unfold transverse
    rw [mul_left_comm, RefinedFlight.impact]
  have hi : Tendsto (fun k => transverse f.b + mesh k * pitch true)
      atTop (𝓝 (transverse f.b)) := by
    simpa using ((RefinedFlight.fine.mono_right nhdsWithin_le_nhds).mul_const
      (pitch true)).const_add (transverse f.b)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi
  · intro k
    exact (a k).symm.le.trans (mul_le_mul_of_nonneg_left
      (bracket _ (u k) (v k)).2.1 (meshPos k).le)
  · intro k
    have h := mul_le_mul_of_nonneg_left (bracket (flight f j b k) (u k) (v k)).2.2 (meshPos k).le
    rwa [mul_add,a] at h

theorem incomingLimit (f : Flight) (j : CubicSite) (b : f.b = lateral j)
    (N : ℕ → ℕ) (ok : ∀ᶠ k in atTop, ∀ t, t = (flight f j b k).a ∨
      t = (flight f j b k).c → 0 < PulseFlyby.energy (flight f j b k) (N k) t) :
    Tendsto (fun k => mesh k * incomingAt (flight f j b k) (N k) 0) atTop
      (𝓝 (transverse f.b)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [ok] with k hk
  rw [(incomingLine _ _ hk).2.2.2]
  unfold transverse
  rw [mul_left_comm, RefinedFlight.impact]

/-- The one-axis readout gives the projected impact. For the planar
launch this equals the full reference impact after changing units. -/
theorem planar (f : Flight) (j : CubicSite) (b : f.b = lateral j) (plane : j 0 = 0) :
    transverse f.b = conversion * Dynamic.impact j := by
  have pos : 0 < (f.b:ℝ) := by exact_mod_cast f.side
  have e : Dynamic.impact j = (f.b:ℝ) / Real.sqrt 2 := by
    rw [Dynamic.impact,plane,← b,Int.cast_zero,zero_pow (by decide : 2 ≠ 0),zero_add,
      Real.sqrt_div (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_of_pos pos]
  rw [e,conversion,reciprocal,transverse,pitchEq,Nat.cast_one,one_mul,div_mul_div_comm,
    ← sq,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

/-- In the planar experiment the clock station converges to the reference
impact even for odd lateral labels. The interval 3k is before the flight
arrives for every upstream launch, since the dilation is 6k+1. -/
theorem roundedCalibration (f : Flight) (j : CubicSite) (b : f.b = lateral j)
    (plane : j 0 = 0) (up : depth j < 0) :
    Tendsto (fun k => ObserverAudit.slowing (flight f j b k)
      (clock (outer (flight f j b k))) (3*k) (mesh k)) atTop
      (𝓝 ((conversion * mu) / transverse f.b)) := by
  have cv := conversionPos
  have ht : 0 < transverse f.b :=
    mul_pos (pitchPos true) (by exact_mod_cast f.side)
  have hd : 0 < Dynamic.impact j := by
    rw [planar f j b plane] at ht
    exact pos_of_mul_pos_right ht cv.le
  have a := (roundedRange f j b (fun _ => 0) (fun _ => 0)).div_const conversion
  rw [planar f j b plane,mul_div_cancel_left₀ _ cv.ne'] at a
  rw [planar f j b plane,mul_div_mul_left _ _ cv.ne']
  apply ObserverAudit.clockLimit (flight f j b) (site j)
    (fun k => clock (outer (flight f j b k))) (fun _ => rfl)
    (fun k => 3*k) mesh meshPos (RefinedFlight.fine.mono_right nhdsWithin_le_nhds) hd
  · apply a.congr
    intro k
    rw [profileUnits, mul_left_comm, mul_div_cancel_left₀ _ cv.ne']
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
    refine ⟨by omega,?_⟩
    rw [RefinedFlight.dep,clockDepth]
    have bound := mul_le_mul_of_nonneg_left (show depth j ≤ -1 by omega)
      (show 0 ≤ (mulN k:ℤ) by positivity)
    unfold mulN at *
    omega

/-- The reported difference itself, without identifying a lattice count
with a measured length. Neither time offset needs to converge. -/
theorem matchingLimit (f : Flight) (j : CubicSite) (b : f.b = lateral j)
    (u v : ℕ → ℝ) (N : ℕ → ℕ) (ok : ∀ᶠ k in atTop, ∀ t,
      t = (flight f j b k).a ∨ t = (flight f j b k).c →
      0 < PulseFlyby.energy (flight f j b k) (N k) t) :
    Tendsto (fun k => mesh k * (range true (outer (flight f j b k)) (u k) (v k) -
      incomingAt (flight f j b k) (N k) 0)) atTop (𝓝 0) := by
  simpa only [mul_sub,sub_self] using
    (roundedRange f j b u v).sub (incomingLimit f j b N ok)

end LightDeflection.RadarMatch
