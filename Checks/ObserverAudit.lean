import LightDeflection.ClockWindow
import LightDeflection.LaunchScores
import LightDeflection.PulseFlyby
import LightDeflection.StandardFrame

noncomputable section
namespace LightDeflection.ObserverAudit
open Filter Topology LeanEinstein LeanEinstein.Stage2
open LightDeflection.PulseFlyby
open scoped LeanEinstein.Stage2

open Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
/-- Each receiver can have its own transverse conversion. The axial conversion
is the reciprocal scale for the entire span. All are relative to the native
coordinate conventions already included in centerAt and separation. -/
def heading (x : Joint.Shot) (u : Joint.Span x) (lat : ℤ → ℝ → ℝ)
    (ax : ℝ → ℝ) (s : ℝ) :=
  Real.arctan (ax s * ((lat u.hi s * Joint.centerAt x u.hi s -
    lat u.lo s * Joint.centerAt x u.lo s) / Dynamic.Flyby.separation u.lo u.hi))

/-- A testable calibration condition on the source-off apparatus. No
restriction that the derivatives of the three scales agree. -/
structure Matched (x : Joint.Shot) (u : Joint.Span x) (lat : ℤ → ℝ → ℝ)
    (ax : ℝ → ℝ) : Prop where
  high : DifferentiableAt ℝ (lat u.hi) 0
  low : DifferentiableAt ℝ (lat u.lo) 0
  axial : DifferentiableAt ℝ ax 0
  hi : ax 0 * lat u.hi 0 = 1
  lo : ax 0 * lat u.lo 0 = 1

theorem headingRate (x : Joint.Shot) (u : Joint.Span x) (lat : ℤ → ℝ → ℝ)
    (ax : ℝ → ℝ) (cal : Matched x u lat ax) :
    HasDerivAt (heading x u lat ax) (Joint.slopeAt x 0 u) 0 := by
  have h := cal.high.hasDerivAt.fun_mul (Joint.centerSlope x 0 _ u.leave)
  have l := cal.low.hasDerivAt.fun_mul (Joint.centerSlope x 0 _ u.enter)
  have a := cal.axial.hasDerivAt.fun_mul
    ((h.sub l).div_const (Dynamic.Flyby.separation u.lo u.hi))
  have r := (Real.hasDerivAt_arctan _).comp 0 a
  unfold heading
  simpa [ Joint.slopeAt, Function.comp_def, Joint.centerZero, ← mul_div_assoc,
    mul_sub, ← mul_assoc, cal.hi, cal.lo] using! r

def angle (f : Flight) (N : ℕ) (h : measurable f N) (lat : ℤ → ℝ → ℝ)
    (front back : ℝ → ℝ) (s : ℝ) :=
  heading (shot f N) (initial f N h) lat front s -
  heading (shot f N) (finalSpan f N h) lat back s

theorem angleRate (f : Flight) (N : ℕ) (h : measurable f N) (lat : ℤ → ℝ → ℝ)
    (front back : ℝ → ℝ)
    (p : Matched (shot f N) (initial f N h) lat front)
    (q : Matched (shot f N) (finalSpan f N h) lat back) :
    HasDerivAt (angle f N h lat front back) (turn f N) 0 := by
  have r := (headingRate _ _ _ _ p).sub (headingRate _ _ _ _ q)
  simp only [Joint.slopeAt, Passage.exactReading] at r
  exact r

/-- Compare the actual finite four-plane reading with a clock on the
point-source history. Both see the same native source parameter. The station
is a reference on the background, not a clock embedded in the pulse. -/
theorem weakReading (f : Flight) (N : ℕ) (h : measurable f N) (lat : ℤ → ℝ → ℝ)
    (front back : ℝ → ℝ)
    (p : Matched (shot f N) (initial f N h) lat front)
    (q : Matched (shot f N) (finalSpan f N h) lat back)
    (n : ℕ) (i : Site) (live : c19SliceKernel i / χref ≠ 0) :
    Tendsto (fun s => angle f N h lat front back s / relativeDent s n i)
      (𝓝[≠] 0) (𝓝 (turn f N / (c19SliceKernel i / χref))) := by
  have a := (angleRate f N h lat front back p q).tendsto_slope_zero
  have d := ((measured_point_response n).2.1 i).tendsto_slope_zero
  have z : angle f N h lat front back 0 = 0 := by
    simp [angle, heading, Joint.centerZero]
  simp only [zero_add, z, Standard.zeroDent, sub_zero, smul_eq_mul] at a d
  apply (a.div d live).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact mul_div_mul_left _ _ (inv_ne_zero (show s ≠ 0 from hs))

/-- The fixed two-site launch, viewed through the existing clock API. -/
def stationShot (j : CubicSite) : Receiver.Shot :=
  ⟨exampleLaunch, Real.pi / 3, tandem j, j, by simp [tandem]⟩

def elapsed (f : Flight) (i : CubicSite) (m : ℕ) (s : ℝ) :=
  Receiver.watch (lit f.run s) i m / Receiver.watch (lit f.run 0) i m

/-- Actual duration ratio on this very run, before the disturbance arrives. -/
theorem sameFlight (f : Flight) (N : ℕ) (h : measurable f N) (lat : ℤ → ℝ → ℝ)
    (front back : ℝ → ℝ)
    (p : Matched (shot f N) (initial f N h) lat front)
    (q : Matched (shot f N) (finalSpan f N h) lat back)
    (j i : CubicSite) (launch : f.run = Modes.setup j)
    (m : ℕ) (hm : 0 < m) (quiet : depth j + 2*(m:ℤ) ≤ depth i)
    (live : c19SliceKernel i / χref ≠ 0) :
    Tendsto (fun s => angle f N h lat front back s / (1 - elapsed f i m s))
      (𝓝[≠] 0) (𝓝 (turn f N / (c19SliceKernel i / χref))) := by
  have w : ∀ᶠ s : ℝ in 𝓝 0, elapsed f i m s = 1 - relativeDent s 0 i := by
    unfold elapsed
    rw [launch]
    exact Receiver.clockRatio (stationShot j) i hm quiet
  apply (weakReading f N h lat front back p q 0 i live).congr'
  filter_upwards [w.filter_mono nhdsWithin_le_nhds] with s hs
  rw [hs, sub_sub_cancel]

/-- Positive sign for slowing. Derivative in the shared source convention. -/
def slowing (f : Flight) (i : CubicSite) (m : ℕ) (a : ℝ) :=
  -deriv (fun σ => elapsed f i m (σ/a)) 0

theorem clockLimit (f : ℕ → Flight) (j i : ℕ → CubicSite)
    (launch : ∀ k, (f k).run = Modes.setup (j k)) (m : ℕ → ℕ)
    (a : ℕ → ℝ) (ha : ∀ k, 0 < a k) (mesh : Tendsto a atTop (𝓝 0))
    {d : ℝ} (hd : 0 < d)
    (sep : Tendsto (fun k => a k * latticeRadius (i k)) atTop (𝓝 d))
    (pre : ∀ᶠ k in atTop, 0 < m k ∧ depth (j k) + 2*(m k:ℤ) ≤ depth (i k)) :
    Tendsto (fun k => slowing (f k) (i k) (m k) (a k)) atTop (𝓝 (mu/d)) := by
  have w := (Receiver.windowResponse (fun k => stationShot (j k)) a i m ha mesh hd sep pre).neg
  rw [neg_neg] at w
  apply w.congr
  intro k
  unfold slowing elapsed
  rw [launch]
  rfl

/-- The same measurement as in sameFlight, now in the exact convention
used for the refinement test. Both source derivatives acquire 1/a once. -/
theorem normalizedReading (f : Flight) (N : ℕ) (h : measurable f N)
    (lat : ℤ → ℝ → ℝ) (front back : ℝ → ℝ)
    (p : Matched (shot f N) (initial f N h) lat front)
    (q : Matched (shot f N) (finalSpan f N h) lat back)
    (j i : CubicSite) (launch : f.run = Modes.setup j)
    (m : ℕ) (hm : 0 < m) (quiet : depth j + 2*(m:ℤ) ≤ depth i)
    (a : ℝ) (ha : 0 < a) (live : 0 < slowing f i m a) :
    Tendsto (fun s => angle f N h lat front back s / (1 - elapsed f i m s))
      (𝓝[≠] 0) (𝓝 ((turn f N / a) / slowing f i m a)) := by
  have w : ∀ᶠ s : ℝ in 𝓝 0, elapsed f i m s = 1 - relativeDent s 0 i := by
    unfold elapsed
    rw [launch]
    exact Receiver.clockRatio (stationShot j) i hm quiet
  have hh := (hasDerivAt_id' (0:ℝ)).div_const a
  have u : Tendsto (fun s : ℝ => s / a) (𝓝 0) (𝓝 0) := by
    simpa using! hh.continuousAt.tendsto
  have hc : HasDerivAt (fun s => relativeDent s 0 i) (c19SliceKernel i/χref) (0 / a) := by
    rw [zero_div]
    exact (measured_point_response 0).2.1 i
  have eq : slowing f i m a = (c19SliceKernel i / χref) / a := by
    have de : (fun s => elapsed f i m (s/a)) =ᶠ[𝓝 0]
        (fun s => 1 - relativeDent (s/a) 0 i) := u.eventually w
    unfold slowing
    have dd := ((hc.comp 0 hh).const_sub 1).deriv
    simp only [Function.comp_def] at dd
    rw [de.deriv_eq, dd, neg_neg]
    ring
  rw [eq] at live ⊢
  have nz : c19SliceKernel i / χref ≠ 0 := by
    intro e
    rw [e, zero_div] at live
    exact lt_irrefl _ live
  rw [div_div_div_cancel_right₀ ha.ne']
  exact sameFlight f N h lat front back p q j i launch m hm quiet nz

/-- The co-radial clock test is equivalent in both directions to the
comparison at a fixed cut and impact d in the reference geometry. It does
not assert that a chosen clock is at that impact, or that a limit exists. -/
theorem clockTest (f : ℕ → Flight) (N : ℕ → ℕ) (i : ℕ → CubicSite)
    (m : ℕ → ℕ) (a : ℕ → ℝ) {d : ℝ} (hd : 0 < d)
    (cal : Tendsto (fun k => slowing (f k) (i k) (m k) (a k)) atTop (𝓝 (mu/d)))
    (C : ℝ) :
    Tendsto (fun k => (turn (f k) (N k) / a k) / slowing (f k) (i k) (m k) (a k))
      atTop (𝓝 C) ↔
    Tendsto (fun k => d * (turn (f k) (N k) / a k)) atTop (𝓝 (C * mu)) := by
  have pos := div_pos mu_pos hd
  constructor
  · intro h
    have w := (h.mul cal).const_mul d
    rw [show d * (C * (mu/d)) = C * mu by field_simp] at w
    apply w.congr'
    filter_upwards [cal.eventually_ne pos.ne'] with k hk
    simp only [div_mul_cancel₀ _ hk]
  · intro h
    have w := h.div (cal.const_mul d) (mul_pos hd pos).ne'
    rw [show C * mu / (d * (mu / d)) = C by have := mu_pos; field_simp] at w
    apply w.congr
    intro k
    exact mul_div_mul_left _ _ hd.ne'

end LightDeflection.ObserverAudit
