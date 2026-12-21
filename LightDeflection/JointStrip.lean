import LightDeflection.JointLimit
noncomputable section
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.Matter
set_option maxHeartbeats 1800000

namespace LightDeflection.Joint

variable {x : Shot} (u : Span x)

/-- Direct transverse carrier flux inside the strip in a frame centered
at its entrance. The centering moves with the source strength. -/
def stripSignal (s : ℝ) :=
  ∑ i ∈ strip (reach x.j.A (x.N+1)) u.lo u.hi, ∑ d,
    (Flyby.offset x.b i d - centerAt x u.lo s) * Carrier.across x.j s x.N i d

/-- The carrier exchange with the other fields cannot be discarded.
Each term here is a native quantity in the strip. -/
theorem stripWork (s : ℝ) :
    stripSignal u s = ∑ i ∈ strip (reach x.j.A (x.N+1)) u.lo u.hi,
      ((arm x.b i - centerAt x u.lo s) *
        (Carrier.energy (lit x.j s) x.N i - Carrier.energy (lit x.j s) 0 i -
         Carrier.work x.j s x.N i) -
        (∑ d, sideways d * Carrier.across x.j s x.N i d)/2) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [Carrier.atSite,add_sub_cancel_left,Finset.mul_sum,Finset.sum_div,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  rw [Flyby.offset,armStep x.b i d]
  ring

theorem stripBalance (s : ℝ) :
    stripSignal u s =
      (Carrier.net x.j s x.N u.lo (Flyby.offset x.b) -
       Carrier.net x.j s x.N u.hi (Flyby.offset x.b)) -
      centerAt x u.lo s * (Carrier.net x.j s x.N u.lo mass -
       Carrier.net x.j s x.N u.hi mass) := by
  have cuts (w : Bond) (e : evenBond w) :
      Carrier.net x.j s x.N u.lo w - Carrier.net x.j s x.N u.hi w =
        ∑ i ∈ strip (reach x.j.A (x.N+1)) u.lo u.hi, ∑ d, w i d * Carrier.across x.j s x.N i d := by
    have ord := u.ordered
    rw [Carrier.cut _ _ _ _ e,Carrier.cut _ _ _ _ e,downstream,downstream,strip,
      Finset.sum_filter,Finset.sum_filter,Finset.sum_filter,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> first | omega | ring
  rw [cuts _ (evenOffset x.b),cuts _ evenMass]
  simp only [stripSignal,mass,one_mul,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum]

theorem stripCentered :
    stripSignal u =ᶠ[𝓝 0] fun s =>
      (centerAt x u.lo s - centerAt x u.hi s) * Carrier.net x.j s x.N u.hi mass := by
  have pos (t : ℤ) (p : 0 < Carrier.net x.j 0 x.N t mass) :=
    (Carrier.smoothNet x.j x.N t mass).continuousAt.eventually (lt_mem_nhds p)
  filter_upwards [pos u.lo u.enter,pos u.hi u.leave] with s a b
  have h : Carrier.net x.j s x.N u.lo mass ≠ 0 := ne_of_gt a
  have k : Carrier.net x.j s x.N u.hi mass ≠ 0 := ne_of_gt b
  rw [stripBalance,centerAt,centerAt]
  field_simp
  ring

def stripScale := Carrier.net x.j 0 x.N u.hi mass * Flyby.separation u.lo u.hi

theorem widthPos : 0 < Flyby.separation u.lo u.hi :=
  sub_pos.mpr (by exact_mod_cast u.ordered)

theorem stripSlope (ω : ℝ) :
    HasDerivAt (stripSignal u) (-(slopeAt x ω u) * stripScale u) 0 := by
  have h := ((centerSlope x ω _ u.enter).sub (centerSlope x ω _ u.leave)).mul
    (Carrier.smoothNet x.j x.N u.hi mass).hasDerivAt
  have w := (widthPos u).ne'
  apply HasDerivAt.congr_of_eventuallyEq _ (stripCentered u)
  simp only [Pi.sub_apply,centerZero,sub_zero,zero_mul,add_zero] at h
  convert h using 1
  unfold slopeAt stripScale
  field_simp
  ring

def stripRead (s : ℝ) := stripSignal u s / stripScale u

theorem stripReadSlope (ω : ℝ) :
    HasDerivAt (stripRead u) (-(slopeAt x ω u)) 0 := by
  have p : 0 < stripScale u := mul_pos u.leave (widthPos u)
  have h := (stripSlope u ω).div_const (stripScale u)
  rw [mul_div_cancel_right₀ _ p.ne'] at h
  exact h

variable (a : Sample)

/-- Keep the variation in total charge when comparing endpoints. -/
def bodyRead (s : ℝ) :=
  (change a.p s - ends a.p 0 * totalCharge a.p s) / totalCharge a.p 0

theorem bodyReadSlope : HasDerivAt (bodyRead a) (bodyRate a.p) 0 :=
  (a.smoothChange.hasDerivAt.sub
    (a.smoothAmount.hasDerivAt.const_mul (ends a.p 0))).div_const _

theorem bodyReadExact :
    bodyRead a =ᶠ[𝓝 0] fun s => totalCharge a.p s / totalCharge a.p 0 *
      (bodyMean a.p s - bodyMean a.p 0) := by
  filter_upwards [matchMean a.p] with s h
  rw [bodyRead,change,h,(matchMean a.p).self_of_nhds]
  ring

/-- A single field record. No division by weak matter acceleration. -/
def pairedRead (c s : ℝ) :=
  a.impact * (stripRead a.outgoing s - stripRead a.incoming s) -
    c * (a.massScale * bodyRead a s)

theorem pairedSlope (c ω : ℝ) :
    HasDerivAt (pairedRead a c) (optical a ω - c * material a) 0 := by
  have l := ((stripReadSlope a.outgoing ω).sub (stripReadSlope a.incoming ω)).const_mul a.impact
  rw [neg_sub_neg] at l
  exact l.sub (((bodyReadSlope a).const_mul a.massScale).const_mul c)

theorem pairedZero (c : ℝ) : pairedRead a c 0 = 0 := by
  simp only [pairedRead,stripRead,(stripCentered a.outgoing).self_of_nhds,
    (stripCentered a.incoming).self_of_nhds,centerZero,(bodyReadExact a).self_of_nhds]
  ring

theorem nativeResponse (c ω : ℝ) :
    Tendsto (fun s => pairedRead a c s / s) (𝓝[≠] 0) (𝓝 (optical a ω - c * material a)) :=
  slopeQuotient (pairedSlope a c ω) (pairedZero a c)



/-- A small-source estimate at each fixed observation. No uniform
source radius in the refinement or scattering limit is assumed. -/
def linearError (f : ℝ → ℝ) (b e : ℝ) :=
  ∀ᶠ s in 𝓝[≠] (0:ℝ), |f s - b*s| ≤ e*|s|

theorem slopeBound {f : ℝ → ℝ} {v b e : ℝ} (d : HasDerivAt f v 0) (z : f 0 = 0)
    (h : linearError f b e) : |v - b| ≤ e := by
  apply le_of_tendsto ((slopeQuotient d z).sub_const b).abs
  filter_upwards [h,self_mem_nhdsWithin] with s t hs
  have ne : s ≠ 0 := hs
  change |f s / s - b| ≤ e
  rw [div_sub' ne,abs_div,div_le_iff₀ (abs_pos.mpr ne)]
  simpa only [mul_comm] using t

variable {ι : Type} {F : Filter ι} (a : ι → Sample) (ω strength : ι → ℝ)
  {K : ℝ} (c : ℝ)

def scaledBody (i : ι) (s : ℝ) := strength i * ((a i).massScale * bodyRead (a i) s)
def scaledResidual (i : ι) (s : ℝ) := strength i * pairedRead (a i) c s

theorem fromStrips {e d : ι → ℝ} (ed : Tendsto e F (𝓝 0)) (dd : Tendsto d F (𝓝 0))
    (k : 0 < K)
    (body : ∀ᶠ i in F, linearError (scaledBody a strength i) K (e i))
    (joint : ∀ᶠ i in F, linearError (scaledResidual a strength c i) 0 (d i)) :
    Tendsto (fun i => strength i * material (a i)) F (𝓝 K) ∧
    Tendsto (fun i => strength i * optical (a i) (ω i)) F (𝓝 (c*K)) ∧
    Tendsto (fun i => optical (a i) (ω i) / material (a i)) F (𝓝 c) := by
  have cal : Tendsto (fun i => strength i * material (a i)) F (𝓝 K) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun i => dist_nonneg) _ ed
    filter_upwards [body] with i h
    rw [Real.dist_eq]
    have z : scaledBody a strength i 0 = 0 := by
      rw [scaledBody,(bodyReadExact (a i)).self_of_nhds]
      ring
    exact slopeBound (((bodyReadSlope (a i)).const_mul (a i).massScale).const_mul _) z h
  have cancel : Tendsto (discrepancy a strength c) F (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ dd
    filter_upwards [joint] with i h
    have z : scaledResidual a strength c i 0 = 0 := by
      rw [scaledResidual,pairedZero,mul_zero]
    have v := slopeBound ((pairedSlope (a i) c (ω i)).const_mul (strength i)) z h
    rw [sub_zero] at v
    rw [Real.norm_eq_abs,discrepancy,(jointSlope (a i) (ω i) c).deriv]
    exact v
  exact ⟨cal,(reducedComparison a ω strength c cal).mp cancel,
    ratioLimit a ω strength c cal k cancel⟩

/-- The finite sample data alone do not synchronize the two rulers.
This is a test of the interface, not a second physically calibrated lens. -/
def doubleScale (p : Sample) : Sample :=
  {p with massScale := 2 * p.massScale, scalePos := mul_pos (by norm_num) p.scalePos}

theorem calibrationRequired (p : Sample) (w : ℝ) (k : material p ≠ 0) :
    ¬ (optical p w = 4 * material p ∧
       optical (doubleScale p) w = 4 * material (doubleScale p)) := by
  rintro ⟨h,g⟩
  have eq : optical (doubleScale p) w = optical p w := rfl
  have scale : material (doubleScale p) = 2 * material p := by
    change 2 * p.massScale * bodyRate p.p = 2 * (p.massScale * bodyRate p.p)
    ring
  rw [eq,scale] at g
  exact k (by linarith only [h,g])

end LightDeflection.Joint
