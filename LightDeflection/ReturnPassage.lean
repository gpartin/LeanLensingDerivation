import LightDeflection.ChannelPassage
import LightDeflection.BandWindow
import LightDeflection.PulseFlyby
noncomputable section
namespace LightDeflection.ReturnPassage
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic hiding ratio
open LightDeflection.Dynamic.Flyby hiding rotor light
open LightDeflection.Dynamic.Flyby.Modes hiding A B
open LightDeflection.PulseSpeed LightDeflection.PulseComparison LightDeflection.MaxwellReuse
open LightDeflection.BranchID (light)
open LightDeflection.PopulatedFlight (run pulse arrival)
open LightDeflection.ChannelPassage
set_option maxHeartbeats 350000

/-- Finite tones rephase in scaled time. This is an envelope statement. -/
def delay (m k : ℕ) : ℝ := (m:ℝ) * k * (2*Real.pi)

theorem repeatShape {m : ℕ} (hm : 0 < m) (k : ℕ) (s : ℝ) :
    PulseSpeed.shape m (s-delay m k) = PulseSpeed.shape m s := by
  have e : circle (-(2*Real.pi)) = 1 := by
    apply Complex.ext <;> simp [circle]
  have nz : (m:ℝ) ≠ 0 := by positivity
  unfold PulseSpeed.shape
  apply congrArg ((m:ℂ)⁻¹ * ·)
  apply Finset.sum_congr rfl
  intro i _
  rw [show (s-delay m k)*PulseSpeed.band m i =
      s*PulseSpeed.band m i + ((i*k:ℕ):ℝ)*(-(2*Real.pi)) by
        unfold delay PulseSpeed.band; push_cast; field_simp; ring,
    ← circleTimes,← circlePow,e,one_pow,mul_one]

def crest (d : C19Neighbor) := flow d pass (model 1)

theorem rephase {m : ℕ} (hm : 0 < m) (k : ℕ) (d : C19Neighbor) :
    profileAt m d (0-delay m k) pass = crest d := by
  have c : circle 0 = 1 := by apply Complex.ext <;> simp [circle]
  have o : PulseSpeed.shape m 0 = 1 := by
    have nz : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    simp [PulseSpeed.shape,c,nz]
  unfold profileAt
  rw [repeatShape hm,o]
  rfl

theorem positiveCrest : 0 < crest 14 := by
  have h := ChannelPassage.forward 14 (by decide) (by decide) 1
  unfold crest
  rw [h.1]
  exact h.2.2.2 one_ne_zero

theorem noUniformClearance {m : ℕ} (hm : 0 < m) :
    ¬ Tendsto (fun t : ℝ => profileAt m 14 (0-t) pass) atTop (𝓝 0) := by
  intro h
  have g : Tendsto (delay m) atTop atTop :=
    Tendsto.atTop_mul_const (by positivity)
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < (m:ℝ)))
  have t := h.comp g
  simp only [Function.comp_def,rephase hm] at t
  exact positiveCrest.ne' (tendsto_nhds_unique tendsto_const_nhds t)

/-- Both readings use one finite mask. k is chosen before the mask.
    No infinite recurrence is claimed for an individual masked shot. -/
def peakTime (z : ℝ) (m k : ℕ) := arrival z + delay m k
def checkAt (z : ℝ) (m k j : ℕ) := patchFor (siteAt z j) (PulseSpeed.sample (peakTime z m k) j+3)

def nearCrest (η : ℝ) := {p : Rates | |p pass - crest 14| < η}


theorem atSample {z t : ℝ} (hz : 0 ≤ z) (ht : 0 ≤ t) (m : ℕ)
    (J : ℕ → CubicSite) (F : ℕ → Patch)
    (cover : ∀ j, patchFor (siteAt z j) (PulseSpeed.sample t j+3) ⊆ F j)
    (U : Set Rates) (o : IsOpen U) (mem : profileAt m 14 (arrival z-t) ∈ U) :
    ∀ᶠ j in atTop, ∀ᶠ a : ℝ in 𝓝[≠] 0, ∀ᶠ σ : ℝ in 𝓝 0,
      ChannelPassage.normalized (run (J j) (pulse (F j) j m) a σ) a 14
        (PulseSpeed.sample t j) (siteAt z j) ∈ U := by
  have u := localFlow m 14 mesh (PulseSpeed.sample t) (siteAt z) meshSmall
    (siteLimit hz) (sampleLimit ht)
  filter_upwards [u.eventually (o.mem_nhds mem),
    (meshSmall.mono_right nhdsWithin_le_nhds).eventually (lowTrainLaws BranchID.populated.1 m)]
    with j x y
  have b := ChannelPassage.weak y.1 (PulseSpeed.sample t j) (siteAt z j) 14 (cover j)
  filter_upwards [b.eventually (o.mem_nhds x)] with a g
  exact (ChannelPassage.source (J j) (pulse (F j) j m) a (PulseSpeed.sample t j)
    (siteAt z j) 14).eventually (o.mem_nhds g)

theorem late {z : ℝ} (hz : 0 ≤ z) {m : ℕ} (hm : 0 < m) (k : ℕ) (J : ℕ → CubicSite)
    (F : ℕ → Patch) (cover : ∀ j, checkAt z m k j ⊆ F j)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j in atTop, ∀ᶠ a : ℝ in 𝓝[≠] 0, ∀ᶠ σ : ℝ in 𝓝 0,
      ChannelPassage.normalized (run (J j) (pulse (F j) j m) a σ) a 14
        (PulseSpeed.sample (peakTime z m k) j) (siteAt z j) ∈ nearCrest η := by
  have time : 0 ≤ peakTime z m k :=
    add_nonneg (mul_nonneg (lowSpeed BranchID.populated.1).1.le hz) (by unfold delay; positivity)
  apply atSample hz time m J F cover
  · unfold nearCrest
    apply isOpen_lt <;> fun_prop
  · have eq : arrival z - peakTime z m k = 0-delay m k := by unfold peakTime;ring
    rw [eq]
    change |profileAt m 14 (0-delay m k) pass - crest 14| < η
    rw [rephase hm,sub_self,abs_zero]
    exact hη

/-- Taking the continuous band first suppresses rephasing of the limiting
    envelope. It does not control the tail at fixed nonzero source. -/
def envelope (s : ℝ) := |Real.sinc (s/2)|^2 * crest 14

theorem continuousBand (s : ℝ) :
    Tendsto (fun m => profileAt m 14 s pass) atTop (𝓝 (envelope s)) := by
  apply (((localized s).pow 2).mul_const (crest 14)).congr'
  filter_upwards with m
  have eq : model (PulseSpeed.shape m s) = PulseSpeed.shape m s • model 1 := by
    funext k d
    simp [model]
  rw [profileAt,eq,ChannelPassage.scale]
  rfl

theorem envelopeTail {t : ℝ} (ht : 0 < t) :
    0 ≤ envelope (0-t) ∧ envelope (0-t) ≤ (2/t)^2 * crest 14 := by
  have p := positiveCrest
  have n : (0:ℝ) ≠ (deriv lowPitch light)⁻¹*t :=
    (mul_pos (lowPeak BranchID.populated.1 t).1 ht).ne
  have k := ((lowPeak BranchID.populated.1 t).2.2 0 n).2
  rw [lowSignal,mul_zero,zero_sub,abs_neg,abs_of_pos ht] at k
  unfold envelope
  rw [zero_sub]
  exact ⟨by positivity,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) k 2) p.le⟩

theorem envelopeClears : Tendsto (fun t => envelope (0-t)) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => (2/t)^2 * crest 14) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x:=(2:ℝ))).div_atTop tendsto_id).pow 2).mul_const (crest 14)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    ((eventually_gt_atTop 0).mono fun _ p => (envelopeTail p).1)
    ((eventually_gt_atTop 0).mono fun _ p => (envelopeTail p).2)

/-- Link energy of the unfiltered physical trace controls the signed current
    of both taps. No outgoing or one-way boundary condition. -/
def receiver (p : Tap) : Modes.Window := ⟨p.1,p.2,0,0⟩

theorem tapCost (p : Tap) (q : History) (i : CubicSite) (d : C19Neighbor)
    (h : Summable (fun n => linkAt (Carrier.amp q) n i (nb i d))) :
    Summable (fun n => linkAt ((receiver p).read (Carrier.amp q)) n i (nb i d)) := by
  let f := Carrier.amp q
  let g := fun n => linkAt f n i (nb i d)
  have h1 : Summable (fun n => g (n+1)) := (summable_nat_add_iff 1).mpr h
  have s : Summable (fun n => Modes.mix (receiver p) (g n) (g (n+1)) (g (n+2)) (g (n+3))) := by
    simp only [Modes.mix,receiver,map_zero,zero_mul,add_zero]
    exact ((h.mul_left _).add (h1.mul_left _)).mul_left _
  exact Summable.of_nonneg_of_le (fun _ => linkPositive ..)
    (fun n => windowLink (receiver p) f n i (nb i d)) s

theorem currentSum (p : Tap) (q : History) (i : CubicSite) (d : C19Neighbor) (a : ℝ)
    (h : Summable (fun n => linkAt (Carrier.amp q) n i (nb i d))) :
    Summable (fun n => ChannelPassage.normalized q a d n i p) := by
  have g := tapCost p q i d h
  have u := g.add ((summable_nat_add_iff 1).mpr g)
  have b : Summable (fun n => readAt q d n i p) := by
    apply Summable.of_norm_bounded u
    intro n
    simp only [Real.norm_eq_abs,readAt,flow,ChannelPassage.trace,rowAt,loc,applyTap,linkAt,receiver,
      Modes.Window.read,zero_mul,add_zero]
    exact fluxBound ..
  exact b.div_const _

variable {δ : ℝ} (r : ChannelPassage.Shot) (K : Finset ℤ)
def packet (s : Screen δ) (σ : ℝ) (k : ℤ) (n : ℕ) (p : Tap) :=
  ChannelPassage.normalized (ChannelPassage.signal r σ) r.a r.d n ((lane s k).i r.j) p

def finiteExposure (s : Screen δ) (σ : ℝ) :=
  ∀ k ∈ K, let i := (lane s k).i r.j
           Summable (fun n => linkAt (Carrier.amp (ChannelPassage.signal r σ)) n i (nb i r.d))

def tick (s : Screen δ) (σ : ℝ) (p : Tap) (b : ℤ → ℝ) (n : ℕ) :=
  ∑ k ∈ K, b k * packet r s σ k n p

def seen (s : Screen δ) (σ : ℝ) (p : Tap) (b : ℤ → ℝ) (N : ℕ) :=
  ∑ n ∈ Finset.range N, tick r K s σ p b n

def complete (s : Screen δ) (σ : ℝ) (p : Tap) (b : ℤ → ℝ) :=
  ∑' n, tick r K s σ p b n

theorem summable {s : Screen δ} {σ : ℝ} (h : finiteExposure r K s σ)
    (p : Tap) (b : ℤ → ℝ) : Summable (tick r K s σ p b) := by
  unfold tick
  induction K using Finset.induction_on with
  | empty => simp
  | @insert k S u ih =>
    simp only [Finset.sum_insert u]
    exact ((currentSum p _ _ _ r.a (h k (by simp))).mul_left (b k)).add
      (ih (fun l hl => h l (Finset.mem_insert_of_mem hl)))

theorem finish {s : Screen δ} {σ : ℝ} (h : finiteExposure r K s σ) (p : Tap) (b : ℤ → ℝ) :
    Tendsto (seen r K s σ p b) atTop (𝓝 (complete r K s σ p b)) :=
  (summable r K h p b).hasSum.tendsto_sum_nat

theorem omitted {s : Screen δ} {σ : ℝ} (h : finiteExposure r K s σ) (p : Tap) (b : ℤ → ℝ)
    (N : ℕ) : |complete r K s σ p b - seen r K s σ p b N| ≤
      ∑' n, |tick r K s σ p b (n+N)| := by
  have f := summable r K h p b
  unfold complete seen
  rw [← f.sum_add_tsum_nat_add N,add_comm,add_sub_cancel_right]
  exact PulseFlyby.tailBound f N

def startAt (s : Screen δ) := PulseSpeed.sample (arrival s.z-δ) r.j
def stopAt (s : Screen δ) := startAt r s + (r.width+r.width)

/-- Hold r.F, r.J and the pulse fixed. The old gate is only the middle term. -/
theorem split (s : Screen δ) (σ : ℝ) (p : Tap) (b : ℤ → ℝ) :
    seen r K s σ p b (stopAt r s) =
      seen r K s σ p b (startAt r s) + ∑ k ∈ K, b k * onLane r s k σ p := by
  unfold seen stopAt
  rw [Finset.sum_range_add]
  congr 1
  unfold tick
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp only [onLane,ChannelPassage.current,Finset.sum_apply,Finset.mul_sum]
  rfl

theorem ledger {s : Screen δ} {σ : ℝ} (h : finiteExposure r K s σ) (p : Tap) (b : ℤ → ℝ) :
    complete r K s σ p b =
      (seen r K s σ p b (startAt r s) + ∑ k ∈ K, b k * onLane r s k σ p) +
        ∑' n, tick r K s σ p b (n+stopAt r s) := by
  rw [← split]
  exact ((summable r K h p b).sum_add_tsum_nat_add _).symm

def yieldAt (A E : Screen δ) (σ : ℝ) (N : ℕ) :=
  seen r K E σ pass 1 N / seen r K A σ ChannelPassage.raw 1 N

theorem survival {A E : Screen δ} {σ : ℝ}
    (x : finiteExposure r K A σ) (y : finiteExposure r K E σ)
    (p : 0 < complete r K A σ ChannelPassage.raw 1) :
    Tendsto (yieldAt r K A E σ) atTop
      (𝓝 (complete r K E σ pass 1 / complete r K A σ ChannelPassage.raw 1)) :=
  (finish r K y pass 1).div (finish r K x ChannelPassage.raw 1) p.ne'

def centroid (s : Screen δ) (σ : ℝ) (N : ℕ) :=
  seen r K s σ pass (offsetAt r s) N / seen r K s σ pass 1 N
def finalCenter (s : Screen δ) (σ : ℝ) :=
  complete r K s σ pass (offsetAt r s) / complete r K s σ pass 1

def readable (s : Screen δ) (σ : ℝ) := finiteExposure r K s σ ∧ 0 < complete r K s σ pass 1
theorem centerLimit {s : Screen δ} {σ : ℝ} (x : readable r K s σ) :
    Tendsto (centroid r K s σ) atTop (𝓝 (finalCenter r K s σ)) :=
  (finish r K x.1 pass _).div (finish r K x.1 pass 1) x.2.ne'

def bearing (a b : Screen δ) (σ : ℝ) (N : ℕ) :=
  Real.arctan ((centroid r K b σ N - centroid r K a σ N) / gap r a b)
def finalBearing (a b : Screen δ) (σ : ℝ) :=
  Real.arctan ((finalCenter r K b σ - finalCenter r K a σ) / gap r a b)

theorem bearingLimit {a b : Screen δ} {σ : ℝ} (x : readable r K a σ) (y : readable r K b σ) :
    Tendsto (bearing r K a b σ) atTop (𝓝 (finalBearing r K a b σ)) :=
  (Real.continuous_arctan.tendsto _).comp
    (((centerLimit r K y).sub (centerLimit r K x)).div_const (gap r a b))

def bent (a b c e : Screen δ) (σ : ℝ) (N : ℕ) :=
  (bearing r K a b σ N - bearing r K c e σ N) - (bearing r K a b 0 N - bearing r K c e 0 N)
def change (a b : Screen δ) (σ : ℝ) := finalBearing r K a b σ - finalBearing r K a b 0

theorem afterReturns {a b c e : Screen δ} {σ : ℝ}
    (x : ∀ t, t = a ∨ t = b ∨ t = c ∨ t = e → readable r K t σ ∧ readable r K t 0) :
    Tendsto (bent r K a b c e σ) atTop (𝓝 (change r K a b σ - change r K c e σ)) := by
  obtain ⟨i,I⟩ := x a (.inl rfl)
  obtain ⟨j,J⟩ := x b (.inr (.inl rfl))
  obtain ⟨k,L⟩ := x c (.inr (.inr (.inl rfl)))
  obtain ⟨l,M⟩ := x e (.inr (.inr (.inr rfl)))
  unfold change
  rw [sub_sub_sub_comm]
  exact ((bearingLimit r K i j).sub (bearingLimit r K k l)).sub
    ((bearingLimit r K I J).sub (bearingLimit r K L M))

/-- The early reading is signed. Later returns have no imposed sign. -/
def allowance (s : Screen δ) (σ : ℝ) (p : Tap) :=
  |seen r K s σ p 1 (startAt r s)| +
    ∑' n, |tick r K s σ p 1 (n+stopAt r s)|

theorem gateError {s : Screen δ} {σ : ℝ} (h : finiteExposure r K s σ) (p : Tap) :
    |complete r K s σ p 1 - bank r s K σ p| ≤ allowance r K s σ p := by
  have z := omitted r K h p 1 (stopAt r s)
  rw [split] at z
  simp only [Pi.one_apply,one_mul] at z
  unfold allowance
  rw [bank,Finset.sum_apply]
  exact (le_trans (le_of_eq (congrArg abs (show complete r K s σ p 1 -
    ∑ k ∈ K, onLane r s k σ p = seen r K s σ p 1 (startAt r s) +
    (complete r K s σ p 1 - (seen r K s σ p 1 (startAt r s) + ∑ k ∈ K, onLane r s k σ p))
      by ring))) ((abs_add_le _ _).trans (add_le_add le_rfl z)))

/-- Propagate the finite measurement into an all-time interval. The incident
    allowance must be smaller than the incident reading. -/
theorem escapeError {a e : Screen δ} {σ η : ℝ}
    (ha : finiteExposure r K a σ) (he : finiteExposure r K e σ)
    (g : Good η (bank r a K σ) (bank r e K σ))
    (margin : allowance r K a σ ChannelPassage.raw < bank r a K σ ChannelPassage.raw) :
    let I := bank r a K σ ChannelPassage.raw
    let A := allowance r K a σ ChannelPassage.raw
    let E := allowance r K e σ pass
    let R := complete r K e σ pass 1 / complete r K a σ ChannelPassage.raw 1
    Tendsto (yieldAt r K a e σ) atTop (𝓝 R) ∧ |R-1| < (η*I + E + A)/(I-A) := by
  have x := abs_le.mp (gateError r K ha ChannelPassage.raw)
  have y := abs_le.mp (gateError r K he pass)
  have h := abs_lt.mp g.2.2.2.2.1
  have b : bank r a K σ ChannelPassage.raw - allowance r K a σ ChannelPassage.raw ≤
      complete r K a σ ChannelPassage.raw 1 := by linarith only [x.1]
  have p := lt_of_lt_of_le (sub_pos.mpr margin) b
  refine ⟨survival r K ha he p,?_⟩
  rw [div_sub_one p.ne',abs_div,abs_of_pos p]
  apply lt_of_le_of_lt (div_le_div_of_nonneg_left (abs_nonneg _) (sub_pos.mpr margin) b)
  exact (div_lt_div_iff_of_pos_right (sub_pos.mpr margin)).mpr
    (abs_lt.mpr ⟨by linarith only [h.1,y.1,x.2],by linarith only [h.2,y.2,x.1]⟩)

/-- At fixed refinement and initial support, even one lane eventually
    violates the coverage hypothesis of the finite transmission proof. -/
theorem coneEnd (i : CubicSite) (n : ℕ) :
    ∃ x ∈ reach {i} n, depth x = depth i - 2*(n:ℤ) := by
  induction n with
  | zero => exact ⟨i,by simp [reach],by simp⟩
  | succ n ih =>
    obtain ⟨x,hx,h⟩ := ih
    refine ⟨back x,?_,by rw [retreat,h];omega⟩
    rw [reach]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨x,hx,Finset.mem_image.mpr ⟨14,Finset.mem_univ _,rfl⟩⟩)

theorem fixedLaunch (S : Station δ) (j : ℕ) (F : Patch) :
    ∀ᶠ N : ℕ in atTop, ¬ ChannelPassage.cover S (fun _ => N) j ⊆ F := by
  have t : ∀ᶠ N : ℕ in atTop, ∀ x ∈ F, depth (S.i j) - 2*(N:ℤ) < depth x := by
    apply (eventually_all_finset F).mpr
    intro x _
    filter_upwards [eventually_gt_atTop (depth (S.i j) - depth x).toNat] with N hN
    omega
  filter_upwards [t] with N h
  intro q
  obtain ⟨x,hx,e⟩ := coneEnd (S.i j) N
  have m : x ∈ F := q (Finset.mem_biUnion.mpr ⟨none,Finset.mem_univ _,
    reachMono {S.i j} (by omega : N ≤ S.start j+(N+N)+3) hx⟩)
  exact (h x m).ne e.symm

/-- Once the complete difference is strictly positive, all sufficiently
    late readings are inward, even with sign-changing returns. -/
theorem inward {a b c e : Screen δ} {σ : ℝ}
    (x : ∀ t, t = a ∨ t = b ∨ t = c ∨ t = e → readable r K t σ ∧ readable r K t 0) :
    change r K c e σ < change r K a b σ ↔
      ∃ margin : ℝ, 0 < margin ∧ ∀ᶠ N in atTop, margin < bent r K a b c e σ N := by
  have h := afterReturns r K x
  constructor
  · intro y
    obtain ⟨v,p,q⟩ := exists_between (sub_pos.mpr y)
    exact ⟨v,p,h.eventually (lt_mem_nhds q)⟩
  · rintro ⟨v,p,q⟩
    exact sub_pos.mp (p.trans_le (le_of_tendsto_of_tendsto tendsto_const_nhds h (Filter.Eventually.mono q fun _ hq => le_of_lt hq)))

end LightDeflection.ReturnPassage
