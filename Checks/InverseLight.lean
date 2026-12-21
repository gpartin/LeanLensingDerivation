import Checks.LateSettle
import Checks.PitchScan
import LightDeflection.EmptyProfile

noncomputable section
namespace LightDeflection.InverseLight
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.PulseFlyby (Flight energy moment turn measurable)
open LightDeflection.RadarMatch (Aligned)
open LightDeflection.RefinedFlight (mesh)
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 700000

/-- Two full input layers (including the populated side) fix every future
component. Mode conversion is allowed. Resetting a mode later is not free evolution. -/
theorem uniquePath (r : Run) (s : ℝ) (q : ℕ → Q)
    (freeRun : Stage1.FreelyEvolves Wave.tick q)
    (start : q 0 = lit r s 0) (next : q 1 = lit r s 1) : q = lit r s := by
  have w : Stage1.FreelyEvolves Wave.tick (lit r s) := launched _ _ _ _ _
  have pair (n : ℕ) : q n = lit r s n ∧ q (n+1) = lit r s (n+1) := by
    induction n with
    | zero => exact ⟨start,next⟩
    | succ n ih =>
      refine ⟨ih.2,?_⟩
      rw [forced freeRun n,forced w n,ih.1,ih.2]
  exact funext fun n => (pair n).1

/-- Invert both measured chords, including the time chord which removes
the ambiguity between e and π-e. This is a statement about the input only. -/
theorem onlyPitch (j : CubicSite) (s e : ℝ) (lo : 0 ≤ e) (hi : e ≤ Real.pi) :
    (RefinedFlight.delta (beam exampleLaunch e) j =
       RefinedFlight.delta (lit (Modes.setup j) s) j ∧
     RefinedFlight.spanSq (beam exampleLaunch e) j =
       RefinedFlight.spanSq (lit (Modes.setup j) s) j) ↔ e = Real.pi/3 := by
  rw [(RefinedFlight.locked j s).1,(RefinedFlight.locked j s).2,
    RefinedFlight.timeChord,Wave.phase_exact,RefinedFlight.spaceChord]
  change ((1/19:ℝ)^2 * Modes.symbol e = 22/361 ∧
    2 * (1 - Real.cos (2*e)) = 3) ↔ _
  constructor
  · rintro ⟨t,d⟩
    rw [Modes.diagonal] at t
    have c : Real.cos e = Real.cos (Real.pi/3) := by
      rw [Real.cos_pi_div_three]
      linarith only [t,d]
    exact Real.strictAntiOn_cos.injOn ⟨lo,hi⟩
      ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩ c
  · intro h
    rw [h,Modes.launchSymbol,Real.cos_two_mul,Real.cos_pi_div_three]
    norm_num

/-- The radial equation at the prescribed source-free radius fixes the
population. The same launch then fixes the relative aligned front amplitude. -/
theorem background (u z : FlatClock.Site → ℝ) (i : FlatClock.Site) (j : CubicSite)
    (eq : 12*FlatClock.L (fun l => Stage2.radius 0 (u l)) i +
      (Stage2.w (Stage2.radius 0 (u i)^2) + z i - Stage2.K)*Stage2.radius 0 (u i) = 0) :
    let q := PulseEntry.path j 0
    let x := (q 3).chi (nose j 2) 0
    let y := (q 3).psi (nose j 2) 0
    z i = LeanMetric.pop0^2 ∧
      (∀ r : ℂ, BeamChannels.align 3 * y = r * x ↔ r = -(PulseEntry.ratio:ℂ)) := by
  intro q x y
  obtain ⟨nz,_,v⟩ := PulseEntry.conversion j
  refine ⟨PitchScan.fixedPopulation u z i eq,fun r => ?_⟩
  change BeamChannels.align 3 * y = -(PulseEntry.ratio:ℂ) * x at v
  rw [v]
  exact ⟨fun h => (mul_right_cancel₀ nz h).symm,fun h => by rw [h]⟩

/-- A fixed complex polarization, even with arbitrary nonzero frame rotations,
cannot describe the transverse field on the first two advancing sites. -/
theorem forcedChange (j : CubicSite) {s : ℝ} (bath : Bath (Stage2.history s))
    (u v : ℂ) (hv : v ≠ 0) :
    let q := PulseEntry.path j s
    ¬ ∃ z : ℂ, u * (q 2).psi (nose j 1) 0 = z * (q 2).chi (nose j 1) 0 ∧
      v * (q 3).psi (nose j 2) 0 = z * (q 3).chi (nose j 2) 0 := by
  intro q
  obtain ⟨_,nz,zero,_,_,_,next⟩ := PulseEntry.entry j bath
  rintro ⟨z,a,b⟩
  have hz : z = 0 := (mul_eq_zero.mp (a.symm.trans (by rw [zero,mul_zero]))).resolve_right nz
  rw [hz,zero_mul] at b
  exact mul_ne_zero hv next b

/-- The relative amplitude and phase at the second front site are constrained
by the surrounding fields, with no division by a possibly dark component. -/
theorem allowed (j : CubicSite) {s : ℝ} (bath : Bath (Stage2.history s)) :
    let q := PulseEntry.path j s
    let i := nose j 1
    let l := nose j 2
    let P := (Stage2.history s 2).psi i 2
    let Q := (Stage2.history s 2).psi l 2
    let R := (Stage2.history s 2).chi l 2
    (q 3).psi l 0 * (361 + star Q * P) = -(star R * P) * (q 3).chi l 0 := by
  obtain ⟨_,_,_,_,x,y,_⟩ := PulseEntry.entry j bath
  dsimp only
  rw [x,y]
  ring

/-- A fixed launch already determines the entire mixture. The force
history sets the direct and mixed sum at each receiver independently. -/
def fieldMoment (f : Flight) (N : ℕ) (t : ℤ) :=
  LateSettle.weak f LateSettle.storeLayer N t +
    N * LateSettle.weak f LateSettle.diagonal N t - LateSettle.weak f LateSettle.hist N t

theorem mixedForced (f : Flight) (j : CubicSite) (N : ℕ) (t : ℤ)
    (launch : f.run = Modes.setup j) (side : f.b = lateral j) :
    BeamChannels.mixed f j N t = fieldMoment f N t - BeamChannels.direct f j N t := by
  unfold fieldMoment
  rw [← LateSettle.decomposition,BeamChannels.receiver f j N launch side]
  ring

def span (f : Flight) := Flyby.separation f.d f.e
def center (f : Flight) (N : ℕ) (t : ℤ) := fieldMoment f N t / energy f N t
def incoming (f : Flight) (N : ℕ) :=
  (center f N f.c - center f N f.a) / Flyby.separation f.a f.c

/-- The final force moment required by +4 given the other three readings,
the final flux and the independently observed clock response g. -/
def required (f : Flight) (N : ℕ) (g : ℝ) :=
  energy f N f.e * (center f N f.d + span f * (incoming f N - 4*g))

def room (f : Flight) (N : ℕ) (g : ℝ) := energy f N f.e * span f * g

theorem spanPos (f : Flight) : 0 < span f := sub_pos.mpr (by exact_mod_cast f.outgoing)

theorem roomPos (f : Flight) (N : ℕ) {g : ℝ} (hg : 0 < g) (ok : measurable f N) :
    0 < room f N g :=
  mul_pos (mul_pos (ok _ (.inr (.inr (.inr rfl)))) (spanPos f)) hg

theorem solve (f : Flight) (N : ℕ) (g : ℝ) (ok : measurable f N) :
    required f N g - fieldMoment f N f.e =
      energy f N f.e * span f * (turn f N - 4*g) := by
  have E := ok f.e (.inr (.inr (.inr rfl)))
  have D := spanPos f
  have eq : turn f N = incoming f N - (center f N f.e - center f N f.d) / span f := by
    rw [PulseFlyby.direct,PulseFlyby.integrate]
    simp only [PulseFlyby.project,incoming,center,span,fieldMoment,LateSettle.decomposition]
  have h : energy f N f.e * center f N f.e = fieldMoment f N f.e :=
    mul_div_cancel₀ _ E.ne'
  rw [eq,required,← h]
  field_simp
  ring

theorem inverse (f : Flight) (j : CubicSite) (N : ℕ) {g : ℝ}
    (hg : 0 < g) (ok : measurable f N)
    (launch : f.run = Modes.setup j) (side : f.b = lateral j) :
    turn f N / g = 4 ↔ BeamChannels.mixed f j N f.e =
      required f N g - BeamChannels.direct f j N f.e := by
  rw [mixedForced f j N _ launch side,sub_left_inj,div_eq_iff hg.ne']
  have e := solve f N g ok
  have p := mul_pos (ok f.e (.inr (.inr (.inr rfl)))) (spanPos f)
  constructor
  · intro h
    rw [h,sub_self,mul_zero] at e
    exact (sub_eq_zero.mp e).symm
  · intro h
    rw [h,sub_self] at e
    exact sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left p.ne')

def clockRate (p : Aligned) (k : ℕ) := mesh k *
  ObserverAudit.slowing (p.record k) (p.station k) (p.travel k) (mesh k)

def errorAt (p : Aligned) (k N : ℕ) :=
  let f := p.record k
  let g := clockRate p k
  (required f N g - fieldMoment f N f.e) / room f N g

theorem live (p : Aligned) : ∀ᶠ k in atTop, 0 < clockRate p k := by
  filter_upwards [p.calibration.eventually (lt_mem_nhds (div_pos mu_pos p.profilePos))] with k hk
  exact mul_pos (RefinedFlight.meshPos k) hk

theorem errorEq (p : Aligned) (k N : ℕ) (ok : measurable (p.record k) N)
    (hg : 0 < clockRate p k) :
    errorAt p k N = turn (p.record k) N / clockRate p k - 4 := by
  let f := p.record k
  have E : 0 < energy f N f.e := ok f.e (.inr (.inr (.inr rfl)))
  have D := spanPos f
  change (required f N _ - fieldMoment f N f.e) / room f N _ = turn f N / _ - _
  rw [solve f N _ ok,room]
  field_simp

def ratioAt (p : Aligned) (k N : ℕ) (ok : measurable (p.record k) N) (s : ℝ) :=
  ObserverAudit.angle (p.record k) N ok RadarMatch.latScale RadarMatch.invScale RadarMatch.invScale s /
    RadarMatch.deficit (p.record k) (p.radius k) s

theorem measured (p : Aligned) (N : ℕ → ℕ) :
    ∀ᶠ k in atTop, ∀ ok : measurable (p.record k) (N k),
    Tendsto (ratioAt p k (N k) ok) (𝓝[≠] 0) (𝓝 (4 + errorAt p k (N k))) := by
  filter_upwards [p.readout N,live p] with k read pos
  intro ok
  rw [errorEq p k _ ok pos,add_sub_cancel,clockRate,← div_div]
  exact read ok

/-- Same experiment in each limit. This is a test on the force histories,
without a limit assumption on either polarization or the interference separately. -/
def balances (P : ℕ → Aligned) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ᶠ T : ℝ in atTop, ∀ᶠ k in atTop,
    |errorAt (P i) k (RefinedFlight.cut k T)| < ε

def exactReading (p : Aligned) (T : ℝ) (k : ℕ) (x : ℝ) : Prop :=
  ∃ ok : measurable (p.record k) (RefinedFlight.cut k T),
    Tendsto (ratioAt p k (RefinedFlight.cut k T) ok) (𝓝[≠] 0) (𝓝 x)

/-- The inputs assert existence of the intermediate measurements only.
No sign, target value, polarization weights or outer limit are assumed. -/
theorem four_iff (P : ℕ → Aligned) (x : ℕ → ℝ → ℕ → ℝ) (y : ℕ → ℝ → ℝ) (L : ℕ → ℝ)
    (record : ∀ᶠ i in atTop, ∀ᶠ T in atTop, ∀ᶠ k in atTop,
      exactReading (P i) T k (x i T k))
    (fine : ∀ᶠ i in atTop, ∀ᶠ T in atTop, Tendsto (x i T) atTop (𝓝 (y i T)))
    (late : ∀ᶠ i in atTop, Tendsto (y i) atTop (𝓝 (L i))) :
    Tendsto L atTop (𝓝 4) ↔ balances P := by
  have eq : ∀ᶠ i in atTop, ∀ᶠ T in atTop, ∀ᶠ k in atTop,
      x i T k - 4 = errorAt (P i) k (RefinedFlight.cut k T) := by
    filter_upwards [record] with i hi
    filter_upwards [hi] with T ht
    filter_upwards [ht,measured (P i) (fun k => RefinedFlight.cut k T)] with k hk m
    obtain ⟨ok,h⟩ := hk
    rw [tendsto_nhds_unique h (m ok)]
    ring
  constructor
  · intro h ε pos
    filter_upwards [eq,fine,late,((h.sub_const 4).abs.eventually
      (gt_mem_nhds (by simpa using pos : |(4:ℝ)-4| < ε)))] with i a b c d
    filter_upwards [a,b,(c.sub_const 4).abs.eventually (gt_mem_nhds d)] with T u v w
    filter_upwards [u,(v.sub_const 4).abs.eventually (gt_mem_nhds w)] with k r s
    rw [← r]
    exact s
  · intro h
    refine Metric.tendsto_nhds.mpr fun ε pos => ?_
    filter_upwards [eq,fine,late,h (ε/2) (half_pos pos)] with i a b c d
    rw [Real.dist_eq]
    apply lt_of_le_of_lt _ (half_lt_self pos)
    apply le_of_tendsto (c.sub_const 4).abs
    filter_upwards [a,b,d] with T u v w
    apply le_of_tendsto (v.sub_const 4).abs
    filter_upwards [u,w] with k h₁ h₂
    simpa only [h₁] using h₂.le

/-- A target cannot be attained by assigning an arbitrary interference.
The necessary budget retains signed cancellations over the entire recording. -/
theorem necessary (p : Aligned) (k N : ℕ) (ok : measurable (p.record k) N)
    (hp : 0 < clockRate p k) :
    let f := p.record k
    let j := RadarMatch.start (p.radius k) (p.travel k)
    |4 * clockRate p k - BeamChannels.angle f N (BeamChannels.direct f j N)| ≤
      BeamChannels.error N (BeamChannels.crossAt f j N) + |errorAt p k N| * clockRate p k := by
  intro f j
  have u := BeamChannels.bound f j N (p.identical k).1 (p.identical k).2
  have v : errorAt p k N * clockRate p k = turn f N - 4 * clockRate p k := by
    rw [errorEq p k N ok hp,sub_mul,div_mul_cancel₀ _ hp.ne']
  let d := BeamChannels.angle f N (BeamChannels.direct f j N)
  calc
    |4 * clockRate p k - d| =
        |(turn f N - d) - errorAt p k N * clockRate p k| := by rw [v]; ring_nf
    _ ≤ |turn f N - d| + |errorAt p k N * clockRate p k| := abs_sub _ _
    _ ≤ _ := by rw [abs_mul,abs_of_pos hp]; exact add_le_add u le_rfl

#print axioms uniquePath
#print axioms onlyPitch
#print axioms background
#print axioms necessary
#print axioms forcedChange
#print axioms allowed
#print axioms inverse
#print axioms four_iff

/- The native experiment. No mesh parameter and no continuum premise.
Only the positivity of the common lattice Green kernel is imported from EmptyFar. -/


def g (p : Aligned) := c19SliceKernel (RadarMatch.clock p.r) / χref

theorem positive (p : Aligned) : 0 < g p :=
  div_pos (EmptyFar.kernelPositive _) (by norm_num)

def reading (p : Aligned) (N : ℕ) (ok : measurable p.f N) (s : ℝ) :=
  ObserverAudit.angle p.f N ok RadarMatch.latScale RadarMatch.invScale RadarMatch.invScale s /
    RadarMatch.deficit p.f p.r s

theorem native (p : Aligned) (N : ℕ) (ok : measurable p.f N) :
    Tendsto (reading p N ok) (𝓝[≠] 0) (𝓝 (turn p.f N / g p)) := by
  have d := ObserverAudit.sameFlight p.f N ok RadarMatch.latScale RadarMatch.invScale
    RadarMatch.invScale (RadarMatch.calibrated _ _) (RadarMatch.calibrated _ _)
    (RadarMatch.start p.r p.L) (RadarMatch.clock p.r) p.launch p.L p.upstream
    (by rw [RadarMatch.startDepth,RadarMatch.clockDepth]; omega) (positive p).ne'
  apply d.congr'
  filter_upwards [(RadarMatch.eventClock _ _ _ p.launch p.upstream).filter_mono
    nhdsWithin_le_nhds] with s hs
  unfold reading
  rw [hs.2.1]

theorem nativeInverse (p : Aligned) (N : ℕ) (ok : measurable p.f N) :
    let j := RadarMatch.start p.r p.L
    Tendsto (reading p N ok) (𝓝[≠] 0) (𝓝 4) ↔
      BeamChannels.mixed p.f j N p.f.e =
        required p.f N (g p) - BeamChannels.direct p.f j N p.f.e := by
  intro j
  rw [← inverse p.f j N (positive p) ok p.launch p.side]
  exact ⟨fun h => tendsto_nhds_unique (native p N ok) h,
    fun h => h ▸ native p N ok⟩

/-- A test in fields alone for a fixed lattice. N grows on each history before
taking the outer family limit. The family supplies the impact geometry. No assumed terminal cut. -/
def nativeBalance (P : ℕ → Aligned) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ᶠ N in atTop,
    let f := (P i).f
    measurable f N ∧
    |required f N (g (P i)) - fieldMoment f N f.e| < ε * room f N (g (P i))

theorem exactBand (p : Aligned) (N : ℕ) (ok : measurable p.f N) (ε : ℝ) :
    |required p.f N (g p) - fieldMoment p.f N p.f.e| < ε * room p.f N (g p) ↔
      |turn p.f N / g p - 4| < ε := by
  have e := ok p.f.e (.inr (.inr (.inr rfl)))
  have d := spanPos p.f
  have w := positive p
  have h : required p.f N (g p) - fieldMoment p.f N p.f.e =
      (turn p.f N / g p - 4) * room p.f N (g p) := by
    rw [solve _ _ _ ok,room]
    field_simp
  have r := roomPos _ _ w ok
  rw [h,abs_mul,abs_of_pos r,mul_lt_mul_iff_left₀ r]

/-- Test the measured ratio itself, in order of small source, long observation,
then outer family. No individual time limit is assumed. -/
theorem nativeFour (P : ℕ → Aligned) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ᶠ N in atTop,
      ∃ ok : measurable (P i).f N, ∀ᶠ s in 𝓝[≠] (0:ℝ),
        |reading (P i) N ok s - 4| < ε) ↔ nativeBalance P := by
  constructor
  · intro h ε pos
    filter_upwards [h (ε/2) (half_pos pos)] with i hi
    filter_upwards [hi] with N hn
    obtain ⟨ok,cut⟩ := hn
    refine ⟨ok,(exactBand _ _ ok _).mpr ?_⟩
    exact lt_of_le_of_lt (le_of_tendsto ((native _ _ ok).sub_const 4).abs
      (cut.mono fun _ h₁ => h₁.le)) (half_lt_self pos)
  · intro h ε pos
    filter_upwards [h ε pos] with i hi
    filter_upwards [hi] with N hn
    obtain ⟨ok,cut⟩ := hn
    exact ⟨ok,((native _ _ ok).sub_const 4).abs.eventually
      (gt_mem_nhds ((exactBand _ _ ok _).mp cut))⟩

#print axioms nativeInverse
#print axioms nativeFour

end LightDeflection.InverseLight
