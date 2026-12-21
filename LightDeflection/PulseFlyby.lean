import LightDeflection.PulseGradient
import LightDeflection.PulseSource
noncomputable section
namespace LightDeflection.PulseFlyby
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.Joint
open LightDeflection.Passage (turnKick power total)
set_option maxHeartbeats 500000

/-- Two ordered incoming planes and two ordered outgoing planes on the same run. -/
structure Flight where
  run : Run
  b : ℤ
  sym : Dynamic.reflected b run.A = run.A
  side : 0 < b
  a : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  incoming : a < c
  before : c < 0
  after : 0 < d
  outgoing : d < e

def route (p : Sample) : Flight :=
  ⟨p.x.j,p.x.b,p.x.sym,p.positiveImpact,p.incoming.lo,p.incoming.hi,
    p.outgoing.lo,p.outgoing.hi,p.incoming.ordered,p.upstream,p.downstream,p.outgoing.ordered⟩

variable (f : Flight)
def onPath (t : ℤ) := t = f.a ∨ t = f.c ∨ t = f.d ∨ t = f.e

def project (g : ℤ → ℝ) : ℝ :=
  (g f.c - g f.a) / Flyby.separation f.a f.c -
  (g f.e - g f.d) / Flyby.separation f.d f.e

def energy (N : ℕ) (t : ℤ) := total (power f.run t) N
def moment (N : ℕ) (t : ℤ) := total (turnKick f.run f.b t) N
def center (N : ℕ) (t : ℤ) := Passage.reading f.run f.b t N
def turn (N : ℕ) := project f (center f N)

def measurable (N : ℕ) := ∀ t, onPath f t → 0 < energy f N t

def shot (N : ℕ) : Shot := ⟨f.run,f.b,f.sym,N⟩
theorem energyEq (N : ℕ) (t : ℤ) :
    Carrier.net f.run 0 N t mass = energy f N t := Passage.netSum _ _ _ _ _

def initial (N : ℕ) (h : measurable f N) : Span (shot f N) where
  lo := f.a
  hi := f.c
  ordered := f.incoming
  enter := (energyEq f N f.a).symm ▸ h f.a (.inl rfl)
  leave := (energyEq f N f.c).symm ▸ h f.c (.inr (.inl rfl))

def finalSpan (N : ℕ) (h : measurable f N) : Span (shot f N) where
  lo := f.d
  hi := f.e
  ordered := f.outgoing
  enter := (energyEq f N f.d).symm ▸ h f.d (.inr (.inr (.inl rfl)))
  leave := (energyEq f N f.e).symm ▸ h f.e (.inr (.inr (.inr rfl)))

theorem derivative (N : ℕ) (h : measurable f N) :
    HasDerivAt (Joint.inward (shot f N) (initial f N h) (finalSpan f N h)) (turn f N) 0 := by
  have a := Joint.lightSlope (shot f N) 0 (initial f N h) (finalSpan f N h)
  simp only [lightRate,Joint.slopeAt,Passage.exactReading] at a
  exact a

theorem measuredSample (p : Sample) (ω : ℝ) :
    optical p ω = p.impact * turn (route p) p.x.N := by
  simp only [optical,lightRate,Joint.slopeAt,Passage.exactReading];rfl

theorem projectSub (g h : ℤ → ℝ) :
    project f (fun t => g t - h t) = project f g - project f h := by
  unfold project; ring

/-- A translation and a common tilt cancel. The translation can even
    differ between the two spans. -/
theorem drift (g : ℤ → ℝ) (u v m : ℝ)
    (hin : ∀ t, t = f.a ∨ t = f.c → g t = u + m * t)
    (hout : ∀ t, t = f.d ∨ t = f.e → g t = v + m * t) :
    project f g = 0 := by
  have a : (f.c:ℝ) - f.a ≠ 0 := (sub_pos.mpr (by exact_mod_cast f.incoming)).ne'
  have b : (f.e:ℝ) - f.d ≠ 0 := (sub_pos.mpr (by exact_mod_cast f.outgoing)).ne'
  rw [project,hin _ (.inr rfl),hin _ (.inl rfl),hout _ (.inr rfl),hout _ (.inl rfl)]
  unfold Flyby.separation
  field_simp
  ring

/-- One signed response, with all four final denominators kept separate. -/
def kick (M : ℤ → ℝ) (n : ℕ) :=
  project f (fun t => turnKick f.run f.b t n / M t)

theorem integrate (M : ℤ → ℝ) (N : ℕ) :
    total (kick f M) N = project f (fun t => moment f N t / M t) := by
  simp only [total,kick,project,moment,Finset.sum_sub_distrib,← Finset.sum_div]

theorem direct (N : ℕ) : turn f N = total (kick f (energy f N)) N := by
  rw [integrate];rfl

theorem skip (j : CubicSite) (launch : f.run.A = tandem j) (b : f.b = lateral j)
    (K : ℕ) (clear : depth j+2*((K:ℤ)+1) ≤ f.a) (M : ℤ → ℝ) (n : ℕ) (hn : n < K) :
    kick f M n = 0 := by
  have u := f.incoming
  have v := f.before
  have w := f.after
  have z := f.outgoing
  have off (t : ℤ) (ht : f.a ≤ t) : turnKick f.run f.b t n = 0 := by
    rw [b]
    exact Passage.edgeKick _ launch _ _ (by omega)
  simp only [kick,project,off f.a le_rfl,off f.c u.le,off f.d (by omega),off f.e (by omega),
    zero_div,sub_self]

/-- The omitted times can still contribute to the forward denominator.
    Their states still drive all subsequent times. -/
theorem bypass (j : CubicSite) (launch : f.run.A = tandem j) (b : f.b = lateral j)
    (K : ℕ) (clear : depth j+2*((K:ℤ)+1) ≤ f.a) (N : ℕ) :
    turn f (K+N) = ∑ n ∈ Finset.range N, kick f (energy f (K+N)) (K+n) := by
  rw [direct,total,Finset.sum_range_add,
    Finset.sum_eq_zero (fun n hn => skip f j launch b K clear _ n (Finset.mem_range.mp hn)),
    zero_add]

theorem threeUpdates (j : CubicSite) (launch : f.run.A = tandem j) (b : f.b = lateral j)
    (clear : depth j+8 ≤ f.a) (N : ℕ) :
    turn f (3+N) = ∑ n ∈ Finset.range N, kick f (energy f (3+N)) (3+n) :=
  bypass f j launch b 3 (by omega) N

theorem locked (p : Sample) {m : ℕ} (a : Ranging.Aligned p m)
    (s : Passage.Smooth p.p) (c : ℝ) :
    Tendsto (Joint.combinedSlope p m c (Release.conversion m)) (𝓝[≠] 0)
      (𝓝 ((1 / Real.sqrt 2) * ((p.x.b:ℝ) *
        total (kick (route p) (energy (route p) p.x.N)) p.x.N - c/4 * Passage.timed p m))) := by
  rw [← direct]
  exact Passage.fullRule p a s c

/-- The numerator can be formed from the same native tangent fields.
    All three source inputs and induced forces have already been differentiated. -/
theorem nativeMoment (N : ℕ) (t : ℤ) :
    moment f N t =
      OpticalReflection.scan (OpticalReflection.screen (shot f N)) f.b N t
        (OpticalReflection.wave f.run 0) (OpticalReflection.asymmetric (shot f N)) := by
  have d := HasDerivAt.fun_sum (u:=Finset.range N)
    (fun k _ => (Passage.crossingSmooth f.run t (Flyby.offset f.b) k).hasDerivAt)
  have e : (fun s => ∑ k ∈ Finset.range N, Passage.crossing f.run t (Flyby.offset f.b) k s) =
      fun s => Carrier.net f.run s N t (Flyby.offset f.b) :=
    funext fun _ => (Passage.netSum _ _ _ _ _).symm
  rw [e] at d
  exact d.unique (OpticalReflection.netSlope (shot f N) t)

theorem tandemFields (j : CubicSite) (N : ℕ) (h : f.run = setup j) (b : f.b = lateral j) :
    OpticalReflection.asymmetric (shot f N) = fun n i => PulseInteractions.dy j n i := by
  funext n i
  rw [← PulseInteractions.actual]
  change twiceSummed (oddPart f.b (OpticalReflection.sensitivity f.run)) n i = _
  rw [h,b,PulseResponse.allForces]
  rfl

theorem fieldLaw (j : CubicSite) (N : ℕ) (h : f.run = setup j) (b : f.b = lateral j) :
    turn f N = project f (fun t =>
      OpticalReflection.scan (OpticalReflection.screen (shot f N)) f.b N t
        (OpticalReflection.wave f.run 0) (fun n i => PulseInteractions.dy j n i) /
          energy f N t) := by
  rw [direct,integrate]
  simp only [nativeMoment,tandemFields f j N h b]

/-- A correction to the center is counted with the updated energy. The
    general form also handles return through zero before a valid reading. -/
def shift (t : ℤ) (n : ℕ) :=
  if energy f n t = 0 then center f (n+1) t
  else if energy f (n+1) t = 0 then -center f n t
  else Passage.correction f.run f.b t (center f n t) n / energy f (n+1) t

theorem shiftEq (t : ℤ) (n : ℕ) : shift f t n = center f (n+1) t - center f n t := by
  unfold shift
  split
  · next h =>
    have z : center f n t = 0 := by rw [center,Passage.reading,show total (power f.run t) _ = 0 from h,div_zero]
    rw [z,sub_zero]
  split
  · next h =>
    have z : center f (n+1) t = 0 := by rw [center,Passage.reading,show total (power f.run t) _ = 0 from h,div_zero]
    rw [z,zero_sub]
  · next p q =>
    simpa only [Finset.sum_range_one,Nat.add_zero,center,energy] using
      (Passage.lateShiftLaw f.run f.b t n 1 p q).symm

def change (n : ℕ) := project f (fun t => shift f t n)

theorem changeEq (n : ℕ) : change f n = turn f (n+1) - turn f n := by
  simp only [change,shiftEq,projectSub,turn]

theorem full (N : ℕ) : total (change f) N = turn f N := by
  have z : turn f 0 = 0 := by simp [turn,project,center,Passage.reading,total]
  simp only [total,changeEq,Finset.sum_range_sub,z,sub_zero]

/-- Subtract any common tilt at each update and an independent lateral
    translation on each pair. Neither has to have a convergent time integral. -/
def residual (g : ℕ → ℤ → ℝ) (n : ℕ) :=
  project f (fun t => shift f t n - g n t)

theorem removeDrift (g : ℕ → ℤ → ℝ) (h : ∀ n, project f (g n) = 0) :
    residual f g = change f := by
  funext n
  rw [residual,projectSub,h,sub_zero];rfl

theorem stable {x : ℕ → ℝ} {y : ℝ} (h : Tendsto x atTop (𝓝 y)) (p : 0 < y) :
    ∀ᶠ n in atTop, 0 < x n := h.eventually (lt_mem_nhds p)

theorem available {M : ℤ → ℝ} (pos : ∀ t, onPath f t → 0 < M t)
    (h : ∀ t, onPath f t → Tendsto (fun n => energy f n t) atTop (𝓝 (M t))) :
    ∀ᶠ n in atTop, measurable f n := by
  have a (t) (ht : onPath f t) := stable (h t ht) (pos t ht)
  filter_upwards [a f.a (.inl rfl),a f.c (.inr (.inl rfl)),
    a f.d (.inr (.inr (.inl rfl))),a f.e (.inr (.inr (.inr rfl)))] with n ha hc hd he
  intro t ht
  rcases ht with rfl|rfl|rfl|rfl <;> assumption

theorem complete (h : Summable (change f)) :
    Tendsto (turn f) atTop (𝓝 (∑' n, change f n)) := by
  exact h.hasSum.tendsto_sum_nat.congr (fun n => full f n)

theorem tailBound {g : ℕ → ℝ} (h : Summable g) (N : ℕ) :
    |∑' n, g (n+N)| ≤ ∑' n, |g (n+N)| := by
  have a : Summable (fun n => g (n+N)) := (summable_nat_add_iff N).mpr h
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm a.norm

theorem wholeError (h : Summable (change f)) (N : ℕ) :
    |(∑' n, change f n) - turn f N| ≤ ∑' n, |change f (n+N)| := by
  have a := h.sum_add_tsum_nat_add N
  rw [← a,← full, total,add_sub_cancel_left]
  exact tailBound h N


/-- Exact difference between using the current and the eventual energies. -/
def leak (M : ℤ → ℝ) (N : ℕ) (t : ℤ) :=
  moment f N t * (M t - energy f N t) / (energy f N t * M t)

theorem normalization (M : ℤ → ℝ) (p : ∀ t, onPath f t → 0 < M t)
    (N : ℕ) (h : measurable f N) :
    turn f N - total (kick f M) N = project f (leak f M N) := by
  rw [turn,integrate,← projectSub]
  have a (t) (ht : onPath f t) :
      center f N t - moment f N t / M t = leak f M N t := by
    change moment f N t / energy f N t - _ = _
    rw [leak]
    have b := (h t ht).ne'
    have c := (p t ht).ne'
    field_simp
  simp only [project,a f.a (.inl rfl),a f.c (.inr (.inl rfl)),
    a f.d (.inr (.inr (.inl rfl))),a f.e (.inr (.inr (.inr rfl)))]


theorem transfer {M : ℤ → ℝ} (p : ∀ t, onPath f t → 0 < M t)
    (h : ∀ᶠ n in atTop, measurable f n)
    (err : Tendsto (fun n => project f (leak f M n)) atTop (𝓝 0)) (y : ℝ) :
    Tendsto (turn f) atTop (𝓝 y) ↔ Tendsto (total (kick f M)) atTop (𝓝 y) := by
  constructor
  · intro a
    have b := a.sub err
    rw [sub_zero] at b
    apply b.congr'
    filter_upwards [h] with n hn
    rw [← normalization f M p n hn,sub_sub_cancel]
  · intro a
    have b := a.add err
    rw [add_zero] at b
    apply b.congr'
    filter_upwards [h] with n hn
    exact (eq_add_of_sub_eq' (normalization f M p n hn)).symm

/-- A tail test on the two raw crossing streams. Allows unbounded moment
    variation and does not ask for convergence of any individual center. -/
def mixed (g w : ℕ → ℝ) (k : ℕ) :=
  (∑ i ∈ Finset.range k, |g i|) * |w k|

theorem mixedBound {g w : ℕ → ℝ} {M : ℝ} (a : HasSum w M)
    (b : Summable (mixed g w)) (N : ℕ) :
    |total g N * (M - total w N)| ≤ ∑' n, mixed g w (n+N) := by
  have eq : M - total w N = ∑' n, w (n+N) := by
    rw [← a.tsum_eq,← a.summable.sum_add_tsum_nat_add N,total,add_sub_cancel_left]
  rw [abs_mul,eq]
  refine (mul_le_mul_of_nonneg_left (tailBound a.summable N) (abs_nonneg _)).trans ?_
  rw [← tsum_mul_left]
  have ha : Summable (fun n => |w (n+N)|) := (summable_nat_add_iff N).mpr a.summable.abs
  apply (ha.mul_left _).tsum_le_tsum _ ((summable_nat_add_iff N).mpr b)
  intro n
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  refine (Finset.abs_sum_le_sum_abs g (Finset.range N)).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    (fun _ _ _ => abs_nonneg _)

theorem mixedLimit {g w : ℕ → ℝ} {M : ℝ} (a : HasSum w M)
    (b : Summable (mixed g w)) (p : 0 < M) :
    Tendsto (fun n => total g n * (M - total w n) / (total w n * M)) atTop (𝓝 0) := by
  have h : Tendsto (fun n => total g n * (M - total w n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm _ (tendsto_sum_nat_add (mixed g w))
    intro n
    rw [Real.norm_eq_abs]
    exact mixedBound a b n
  have q := h.div (a.tendsto_sum_nat.mul_const M) (mul_ne_zero p.ne' p.ne')
  rw [zero_div] at q
  exact q

structure Settles (M : ℤ → ℝ) : Prop where
  pos : ∀ t, onPath f t → 0 < M t
  flux : ∀ t, onPath f t → HasSum (power f.run t) (M t)
  tail : ∀ t, onPath f t → Summable (mixed (turnKick f.run f.b t) (power f.run t))

variable {f} {M : ℤ → ℝ}

theorem ready (s : Settles f M) : ∀ᶠ n in atTop, measurable f n :=
  available f s.pos (fun t ht => (s.flux t ht).tendsto_sum_nat)

theorem noLeak (s : Settles f M) :
    Tendsto (fun n => project f (leak f M n)) atTop (𝓝 0) := by
  have a (t) (ht : onPath f t) : Tendsto (fun n => leak f M n t) atTop (𝓝 0) :=
    mixedLimit (s.flux t ht) (s.tail t ht) (s.pos t ht)
  have u := ((a f.c (.inr (.inl rfl))).sub (a f.a (.inl rfl))).div_const (Flyby.separation f.a f.c)
  have v := ((a f.e (.inr (.inr (.inr rfl)))).sub
    (a f.d (.inr (.inr (.inl rfl))))).div_const (Flyby.separation f.d f.e)
  have h := u.sub v
  simp only [sub_zero,zero_div] at h
  exact h

/-- Only the combined series needs to converge in chronological order. -/
theorem wholePulse (s : Settles f M) (y : ℝ) :
    Tendsto (turn f) atTop (𝓝 y) ↔ Tendsto (total (kick f M)) atTop (𝓝 y) :=
  transfer f s.pos (ready s) (noLeak s) y

theorem closeTail {g : ℕ → ℝ} (h : Summable g) (N : ℕ) :
    |(∑' n, g n) - total g N| ≤ ∑' n, |g (n+N)| := by
  rw [← h.sum_add_tsum_nat_add N,total,add_sub_cancel_left]
  exact tailBound h N

theorem inward (s : Settles f M) (h : Summable (kick f M)) (K : ℕ)
    (margin : (∑' n, |kick f M (n+K)|) < total (kick f M) K) :
    0 < (∑' n, kick f M n) ∧ ∀ᶠ n in atTop, measurable f n ∧ 0 < turn f n := by
  have a := (abs_lt.mp ((closeTail h K).trans_lt margin)).1
  have pos : 0 < (∑' n, kick f M n) := by linarith only [a]
  exact ⟨pos,(ready s).and (stable ((wholePulse s _).mpr h.hasSum.tendsto_sum_nat) pos)⟩

/-- Sufficiently small positive sources, for this record. -/
theorem physical {N : ℕ} (a : measurable f N) (u : 0 < turn f N) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), (∀ t, onPath f t → 0 < Carrier.net f.run s N t mass) ∧
      0 < Joint.inward (shot f N) (initial f N a) (finalSpan f N a) s := by
  have p (t) (ht : onPath f t) :
      ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < Carrier.net f.run s N t mass := by
    have h : 0 < Carrier.net f.run 0 N t mass := by rw [energyEq]; exact a t ht
    exact ((Carrier.smoothNet f.run N t mass).continuousAt.eventually
      (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
  have z : Joint.inward (shot f N) (initial f N a) (finalSpan f N a) 0 = 0 := sub_self _
  filter_upwards [p f.a (.inl rfl),p f.c (.inr (.inl rfl)),
    p f.d (.inr (.inr (.inl rfl))),p f.e (.inr (.inr (.inr rfl))),
    (derivative f N a).tendsto_slope_zero_right.eventually (lt_mem_nhds u),
    self_mem_nhdsWithin] with s ha hc hd he h hs
  constructor
  · intro t ht
    rcases ht with rfl|rfl|rfl|rfl <;> assumption
  · change 0 < s at hs
    simp only [zero_add,z,sub_zero,smul_eq_mul] at h
    exact pos_of_mul_pos_right h (inv_nonneg.mpr hs.le)

/-- Signed error for replacing one record by the complete passage.
    Regroup before taking any absolute values. -/
def remainder (f : Flight) (M : ℤ → ℝ) (N : ℕ) :=
  (∑' k, kick f M (k+N)) - project f (leak f M N)

theorem remainderEq (p : ∀ t, onPath f t → 0 < M t) (h : Summable (kick f M))
    (N : ℕ) (a : measurable f N) :
    (∑' k, kick f M k) - turn f N = remainder f M N := by
  rw [remainder,← normalization f M p N a,← h.sum_add_tsum_nat_add N,total]
  ring

theorem sampleReady (p : Sample) : measurable (route p) p.x.N := by
  intro t ht
  rw [← energyEq]
  rcases ht with rfl|rfl|rfl|rfl
  · exact p.incoming.enter
  · exact p.incoming.leave
  · exact p.outgoing.enter
  · exact p.outgoing.leave

theorem weightedError (p : Sample) (s : Settles (route p) M)
    (h : Summable (kick (route p) M)) (m : ℕ) (c : ℝ) :
    (1 / Real.sqrt 2) * ((p.x.b:ℝ) * (∑' k, kick (route p) M k) - c/4 * Passage.timed p m) -
    (1 / Real.sqrt 2) * (Passage.beam p - c/4 * Passage.timed p m) =
    (1 / Real.sqrt 2) * (p.x.b:ℝ) * remainder (route p) M p.x.N := by
  rw [← remainderEq s.pos h _ (sampleReady p)]
  change _ - (1 / Real.sqrt 2) * ((p.x.b:ℝ) * turn (route p) p.x.N - _) = _
  ring

end LightDeflection.PulseFlyby
