import LightDeflection.BranchID
import LightDeflection.LowerArrival
import LightDeflection.PulsePowerCheck
noncomputable section
namespace LightDeflection.PopulatedFlight
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic hiding ratio
open LightDeflection.Dynamic.Flyby hiding rotor
open LightDeflection.Dynamic.Flyby.Modes hiding A B
open LightDeflection.PulseSpeed
open LightDeflection.PulseComparison
open LightDeflection.MaxwellReuse
open LightDeflection.BranchID (light)
open LightDeflection.PulseInteractions (Rate nextRate seedP)
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 800000

/-- j is the launch origin in source coordinates. Only the axial seeds depend on σ. -/
def run (j : CubicSite) (q : History) (a σ : ℝ) :=
  runIn (PulseSpeed.bathAt σ j) q a

theorem evolves (j : CubicSite) (q : History) (a σ : ℝ) :
    Stage1.FreelyEvolves Wave.tick (run j q a σ) := free _ _ _

theorem control (j : CubicSite) (q : History) (a : ℝ) :
    run j q a 0 = shot q a := by
  have h : PulseSpeed.bathAt 0 j = bathRef := by
    unfold PulseSpeed.bathAt bathRef
    apply Prod.ext <;> funext i <;> simp [rad,pop,Stage2.population,Stage2.radius]
  unfold run
  rw [h];rfl

def seed (j : CubicSite) (n : ℕ) : Q :=
  ⟨fun i => ![0,0,seedP (j+i) n],
   fun i => ![0,0,V2.clockAmplitude 1 (1/19) K n * (↑(-c19SliceKernel (j+i)) * haloDirection 2)]⟩

def variation (j : CubicSite) (q : History) (a : ℝ) : ℕ → Q
  | 0 => seed j 0
  | 1 => seed j 1
  | n+2 => nextRate (run j q a 0 (n+1)) (variation j q a n) (variation j q a (n+1))

/-- Differentiate in source strength at fixed pulse amplitude, including both axial phases. -/
theorem native (j : CubicSite) (q : History) (a : ℝ) (n : ℕ) :
    Rate (fun σ => run j q a σ n) (variation j q a n) := by
  have init (k : ℕ) : Rate (fun σ => launchIn (PulseSpeed.bathAt σ j) q k a) (seed j k) := by
    constructor <;> intro i h <;> fin_cases h
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · have r : HasDerivAt (fun s => rad s (j+i)) (-c19SliceKernel (j+i)) 0 := by
        simpa using! (((hasDerivAt_id' (0:ℝ)).mul_const (c19SliceKernel (j+i))).const_sub χref)
      exact (r.ofReal_comp.mul_const (haloDirection 2)).const_mul _
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · exact PulseInteractions.psiSeed (j+i) k
  induction n using Nat.twoStepInduction with
  | zero => exact init 0
  | one => exact init 1
  | more n u v =>
    have e : (fun σ => run j q a σ (n+2)) =
        fun σ => Dynamic.advance Wave.tick (run j q a σ n) (run j q a σ (n+1)) := by
      funext σ
      exact forced (evolves j q a σ) n
    rw [e,variation]
    exact PulseInteractions.chain u v

open LightDeflection.Dynamic.Flyby.Carrier

theorem weakSourcePower (j : CubicSite) (q : History) (a : ℝ) (n : ℕ) (i : CubicSite) :
    Tendsto (fun σ => Carrier.energy (run j q a σ) n i / a^2) (𝓝 0)
      (𝓝 (Carrier.energy (shot q a) n i / a^2)) := by
  have rows (k : ℕ) : Tendsto (fun σ => rowAt (run j q a σ) k i) (𝓝 0)
      (𝓝 (rowAt (shot q a) k i)) := by
    rw [← control j q a]
    apply tendsto_pi_nhds.mpr
    intro d
    exact ((native j q a k).1 (loc i d) 0).continuousAt
  exact (powerLimit (rows n) (rows (n+1))).div_const _

def patternAt (y : ℝ) (r : ℕ) : Frame := fun d =>
  alpha^r * circle ((riseAt d:ℝ)*lowPitch y - r*y)

def lowPower (y : ℝ) := power (patternAt y 0) (patternAt y 1)

theorem lowPowerPositive {y : ℝ} (h : Low y) : 0 < lowPower y := by
  have upper : y < Real.pi := by linarith [h.2.1,Real.pi_pos]
  have a := visibleNegative (L:=22) (by norm_num) (by norm_num) h.1 upper h.2.2
  have j := negativeBranch a (neg_lt_neg upper) (neg_neg_of_pos h.1)
  have u : patternAt y 1 none ≠ patternAt y 0 none := by
    have c : circle 0 = 1 := by apply Complex.ext <;> simp [circle]
    simp [patternAt,riseAt,c]
    intro e
    rw [e] at j
    simp at j
  exact add_pos_of_pos_of_nonneg
    (mul_pos (by norm_num) (Complex.normSq_pos.mpr (sub_ne_zero.mpr u)))
    (Finset.sum_nonneg fun d _ => mul_nonneg (by unfold c19Weight; split <;> norm_num)
      (div_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (by norm_num)))

theorem phaseFactor (y : ℝ) (r n : ℕ) (i : CubicSite) (d : Slots) :
    lowCarrierPhase y (n+r) (loc i d) = lowCarrierPhase y n i * patternAt y r d := by
  unfold lowCarrierPhase patternAt
  rw [depthAt,pow_add,mul_mul_mul_comm (alpha^n) (circle _),circleTimes]
  congr 2
  push_cast
  ring

theorem localLimit {y : ℝ} (h : Low y) (m r : ℕ)
    (ε : ℕ → ℝ) (n : ℕ → ℕ) (i : ℕ → CubicSite) {z t : ℝ}
    (small : Tendsto ε atTop (𝓝[≠] 0))
    (space : Tendsto (fun j => ε j * (depth (i j):ℝ)) atTop (𝓝 z))
    (time : Tendsto (fun j => ε j * (n j:ℝ)) atTop (𝓝 t)) :
    Tendsto (fun j => (lowCarrierPhase y (n j) (i j))⁻¹ • rowAt (lowTrain y (ε j) m) (n j+r) (i j))
      atTop (𝓝 (PulseSpeed.shape m (deriv lowPitch y*z-t) • patternAt y r)) := by
  apply tendsto_pi_nhds.mpr
  intro d
  have v := small.mono_right nhdsWithin_le_nhds
  have s : Tendsto (fun j => ε j * (depth (loc (i j) d):ℝ)) atTop (𝓝 z) := by
    simpa [depthAt,mul_add] using space.add (v.mul_const (riseAt d:ℝ))
  have u : Tendsto (fun j => ε j * ((n j+r:ℕ):ℝ)) atTop (𝓝 t) := by
    simpa [mul_add] using time.add (v.mul_const (r:ℝ))
  apply ((lowTranslation h m ε (fun j => n j+r) (fun j => loc (i j) d) small s u).mul_const
    (patternAt y r d)).congr'
  filter_upwards with j
  simp only [lowRead,phaseFactor,Pi.smul_apply,smul_eq_mul,rowAt,amp]
  have a : patternAt y r d ≠ 0 := by
    have g := lowCarrierNorm y (n j+r) (loc (i j) d)
    rw [phaseFactor,norm_mul,lowCarrierNorm,one_mul] at g
    exact norm_ne_zero_iff.mp (by rw [g]; norm_num)
  have b : lowCarrierPhase y (n j) (i j) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [lowCarrierNorm]; norm_num)
  field_simp

theorem carrierLimit {y : ℝ} (h : Low y) (m : ℕ)
    (ε : ℕ → ℝ) (n : ℕ → ℕ) (i : ℕ → CubicSite) {z t : ℝ}
    (small : Tendsto ε atTop (𝓝[≠] 0))
    (space : Tendsto (fun j => ε j * (depth (i j):ℝ)) atTop (𝓝 z))
    (time : Tendsto (fun j => ε j * (n j:ℝ)) atTop (𝓝 t)) :
    Tendsto (fun j => Carrier.energy (lowTrain y (ε j) m) (n j) (i j)) atTop
      (𝓝 (‖PulseSpeed.shape m (deriv lowPitch y*z-t)‖^2 * lowPower y)) := by
  have a := powerLimit (localLimit h m 0 ε n i small space time)
    (localLimit h m 1 ε n i small space time)
  simp only [powerScale,norm_inv,lowCarrierNorm,inv_one,one_pow,one_mul] at a
  exact a

theorem detector {y : ℝ} (h : Low y) (J : ℕ → CubicSite)
    (ε : ℕ → ℝ) (F : ℕ → Patch) (n : ℕ → ℕ) (i : ℕ → CubicSite) {z t : ℝ}
    (small : Tendsto ε atTop (𝓝[≠] 0))
    (space : Tendsto (fun j => ε j * (depth (i j):ℝ)) atTop (𝓝 z))
    (time : Tendsto (fun j => ε j * (n j:ℝ)) atTop (𝓝 t))
    (cover : ∀ j, patchFor (i j) (n j+1) ⊆ F j)
    (V : Set ℝ) (o : IsOpen V) (v : (lowSignal y z t)^2 * lowPower y ∈ V) :
    ∀ᶠ m in atTop, ∀ᶠ j in atTop, ∀ᶠ s : ℝ in 𝓝[≠] 0, ∀ᶠ σ : ℝ in 𝓝 0,
      Carrier.energy (run (J j) (mask (F j) (lowTrain y (ε j) m)) s σ) (n j) (i j) / s^2 ∈ V := by
  have k := ((localized (deriv lowPitch y*z-t)).pow 2).mul_const (lowPower y)
  filter_upwards [k.eventually (o.mem_nhds v)] with m hm
  filter_upwards [(carrierLimit h m ε n i small space time).eventually (o.mem_nhds hm),
    (small.mono_right nhdsWithin_le_nhds).eventually (lowTrainLaws h m)] with j hj e
  filter_upwards [(weakPower e.1 _ _ (cover j)).eventually (o.mem_nhds hj)] with s hs
  exact (weakSourcePower (J j) _ s (n j) (i j)).eventually (o.mem_nhds hs)


/-- One finite patch for every station and every requested time. -/
def window (Z T : Finset ℝ) (j : ℕ) : Patch :=
  Z.biUnion fun z => T.biUnion fun t => patchFor (siteAt z j) (sample t j + 1)

def pulse (F : Patch) (j m : ℕ) := mask F (lowTrain light (mesh j) m)
def arrival (z : ℝ) := deriv lowPitch light * z

def peak (T : Finset ℝ) (j : ℕ) (a z : ℝ) (q : History) :=
  let E := fun t => Carrier.energy q (sample t j) (siteAt z j) / a^2
  lowPower light / 2 < E (arrival z) ∧
    ∀ t ∈ T, t ≠ arrival z → E t < E (arrival z)

/-- All finite stations read the same packet, including the control σ = 0.
    The source neighborhood may depend on the chosen record and amplitude. -/
theorem passage (J : ℕ → CubicSite) (Z T : Finset ℝ)
    (hz : ∀ z ∈ Z, 0 ≤ z) (ht : ∀ t ∈ T, 0 ≤ t) (hit : ∀ z ∈ Z, arrival z ∈ T)
    (F : ℕ → Patch) (cover : ∀ j, window Z T j ⊆ F j) :
    ∀ᶠ m in atTop, ∀ᶠ j in atTop, ∀ᶠ a : ℝ in 𝓝[≠] 0, ∀ᶠ σ : ℝ in 𝓝 0,
      ∀ z ∈ Z, peak T j a z (run (J j) (pulse (F j) j m) a σ) := by
  have h : Low light := BranchID.populated.1
  have oneStation (z : ℝ) (zz : z ∈ Z) :
      ∀ᶠ m in atTop, ∀ᶠ j in atTop, ∀ᶠ a : ℝ in 𝓝[≠] 0, ∀ᶠ σ : ℝ in 𝓝 0,
      peak T j a z (run (J j) (pulse (F j) j m) a σ) := by
    have meas (t : ℝ) (u : t ∈ T) := detector h J mesh F (sample t) (siteAt z)
      meshSmall (siteLimit (hz z zz)) (sampleLimit (ht t u))
      (fun j _ hi => cover j (Finset.mem_biUnion.mpr ⟨z,zz,Finset.mem_biUnion.mpr ⟨t,u,hi⟩⟩))
    have pos := lowPowerPositive h
    have top (r : ℝ) (p : r < lowPower light) :=
      meas _ (hit z zz) (Set.Ioi r) isOpen_Ioi (by simpa [arrival,lowSignal] using p)
    have each (t : ℝ) (u : t ∈ T) :
        ∀ᶠ m in atTop, ∀ᶠ j in atTop, ∀ᶠ a : ℝ in 𝓝[≠] 0, ∀ᶠ σ : ℝ in 𝓝 0,
        t ≠ arrival z →
        Carrier.energy (run (J j) (pulse (F j) j m) a σ) (sample t j) (siteAt z j) / a^2 <
        Carrier.energy (run (J j) (pulse (F j) j m) a σ) (sample (arrival z) j) (siteAt z j) / a^2 := by
      by_cases e : t = arrival z
      · simp [e]
      have b : z ≠ (deriv lowPitch light)⁻¹*t := by
        intro w
        apply e
        unfold arrival
        rw [w,mul_inv_cancel_left₀ ((lowSpeed h).1).ne']
      have p : (lowSignal light z t)^2 * lowPower light < lowPower light :=
        mul_lt_of_lt_one_left pos (pow_lt_one₀ (abs_nonneg _) ((lowPeak h t).2.2 z b).1 (by decide))
      obtain ⟨r,l,g⟩ := exists_between p
      filter_upwards [top r g,meas t u (Set.Iio r) isOpen_Iio l] with m x y
      filter_upwards [x,y] with j v w
      filter_upwards [v,w] with a d f
      filter_upwards [d,f] with σ hi lo
      exact fun _ => lt_trans lo hi
    filter_upwards [top _ (half_lt_self pos),(eventually_all_finset T).mpr each] with m x y
    filter_upwards [x,(eventually_all_finset T).mpr y] with j v w
    filter_upwards [v,(eventually_all_finset T).mpr w] with a d f
    filter_upwards [d,(eventually_all_finset T).mpr f] with σ r l
    exact ⟨r,l⟩
  filter_upwards [(eventually_all_finset Z).mpr oneStation] with m u
  filter_upwards [(eventually_all_finset Z).mpr u] with j e
  filter_upwards [(eventually_all_finset Z).mpr e] with a g
  exact (eventually_all_finset Z).mpr g

theorem speed {x z : ℝ} (hx : 0 ≤ x) (xz : x < z) :
    0 < (deriv lowPitch light)⁻¹ ∧
    Tendsto (fun j => ((depth (siteAt z j):ℝ) - depth (siteAt x j)) /
      ((sample (arrival z) j:ℝ) - sample (arrival x) j))
      atTop (𝓝 (deriv lowPitch light)⁻¹) :=
  ⟨(lowPeak BranchID.populated.1 0).1,lowTransit BranchID.populated.1 hx xz⟩

def shift (j : CubicSite) (x : Q) : Q := ⟨fun i => x.psi (j+i),fun i => x.chi (j+i)⟩

theorem freeShift (j : CubicSite) (σ : ℝ) (h : Stage1.FreelyEvolves Wave.tick (Stage2.history σ)) :
    Stage1.FreelyEvolves Wave.tick (fun n => shift j (Stage2.history σ n)) := by
  have edge (i : CubicSite) (d : C19Neighbor) : nb (j+i) d = j+nb i d := by
    funext k
    simp only [stepAt,Pi.add_apply];ring
  have lift (v : CubicSite → C3) (i : CubicSite) :
      lap (fun l => v (j+l)) i = lap v (j+i) := by
    funext k
    simp only [Dynamic.lap,scalarC19Laplacian,← show nb = infiniteGeometry.neighbor from rfl,edge]
  have step (x y : Q) :
      Dynamic.advance Wave.tick (shift j x) (shift j y) = shift j (Dynamic.advance Wave.tick x y) := by
    have w (i) : lap (W (shift j y)) i = lap (W y) (j+i) := lift (W y) i
    have c (i) : lap (shift j y).chi i = lap y.chi (j+i) := lift y.chi i
    apply congrArg₂ (fun p r => (⟨p,r⟩:Q)) <;> funext i
    · rw [w];rfl
    · rw [w,c];rfl
  intro n
  dsimp only
  rw [forced h n,← step]
  exact Dynamic.native _ _ _

/-- Outside the pulse cone, the whole state is the original point history. -/
theorem exterior (j : CubicSite) (q : History) (F : Patch) (a σ : ℝ)
    (h : Stage1.FreelyEvolves Wave.tick (Stage2.history σ)) (n : ℕ) (i : CubicSite)
    (hi : i ∉ reach F n) :
    same (run j (mask F q) a σ n) (shift j (Stage2.history σ n)) i ∧
    same (run j (mask F q) a σ (n+1)) (shift j (Stage2.history σ (n+1))) i := by
  apply footprint (evolves _ _ _ _) (freeShift j σ h) _ n i hi
  intro k hk
  have e (m : ℕ) : same (launchIn (PulseSpeed.bathAt σ j) (mask F q) m a)
      (shift j (Stage2.history σ m)) k := by
    obtain ⟨u,v,w,x⟩ := gravityAxial σ m (j+k)
    constructor <;> funext l <;> fin_cases l
    · simp [shift,launchIn,mask,hk,w]
    · simp [shift,launchIn,x]
    · rfl
    · simp [shift,launchIn,mask,hk,u]
    · simp [shift,launchIn,v]
    · rfl
  exact ⟨e 0,e 1⟩

theorem cutoff (j : CubicSite) (q : History) (F : Patch) (a σ : ℝ)
    (h : Stage1.FreelyEvolves Wave.tick (Stage2.history σ)) (N : ℕ) (i : CubicSite)
    (hi : i ∉ reach F (N+1)) (d : C19Neighbor) :
    Modes.accumulated (Carrier.amp (run j (mask F q) a σ)) N i d = 0 := by
  have z (k : ℕ) (l : CubicSite) (out : l ∉ reach F N) (le : k ≤ N+1) :
      Carrier.amp (run j (mask F q) a σ) k l = 0 := by
    cases k with
    | zero =>
      have x := exterior j q F a σ h 0 l (fun g => out (reachMono F (Nat.zero_le _) g))
      exact (congrFun x.1.2 0).trans (gravityAxial σ 0 (j+l)).1
    | succ k =>
      have x := exterior j q F a σ h k l (fun g => out (reachMono F (by omega : k ≤ N) g))
      exact (congrFun x.2.2 0).trans (gravityAxial σ (k+1) (j+l)).1
  rw [reach] at hi
  apply Finset.sum_eq_zero
  intro n hn
  have u := Finset.mem_range.mp hn
  simp [z n i (smaller hi) (by omega),z (n+1) i (smaller hi) (by omega),
    z (n+2) i (smaller hi) (by omega),z n _ (around hi d) (by omega),
    z (n+1) _ (around hi d) (by omega),z (n+2) _ (around hi d) (by omega),Carrier.flux,dotR]

/-- The lateral impact label is a lattice coordinate. It is not a measured length. -/
structure Record where
  origin : CubicSite
  equator : origin 0 = 0
  side : 0 < lateral origin
  F : Patch
  j : ℕ
  m : ℕ
  amplitude : ℝ
  live : amplitude ≠ 0
  N : ℕ

variable (r : Record)

def incident := pulse r.F r.j r.m
def field (σ : ℝ) := Carrier.amp (run r.origin (incident r) r.amplitude σ)
def change : Modes.Field := fun n i => (variation r.origin (incident r) r.amplitude n).chi i 0

/-- Planes use global depth labels. All moments use the local launch axis. -/
def tally (t : ℤ) (w : Flyby.Bond) (σ : ℝ) :=
  BranchID.integral (reach r.F (r.N+1)) (t - depth r.origin) w r.N (field r σ)

def slope (t : ℤ) (w : Flyby.Bond) :=
  Flyby.plane (reach r.F (r.N+1)) (t - depth r.origin) w
    (OpticalReflection.transfer (field r 0) (change r) r.N)

theorem tallyRate (t : ℤ) (w : Flyby.Bond) :
    HasDerivAt (tally r t w) (slope r t w) 0 :=
  BranchID.integralRate (f:=field r) (g:=change r)
    (fun n i => (native r.origin (incident r) r.amplitude n).1 i 0) _ _ _ _

def center (t : ℤ) (σ : ℝ) :=
  tally r t (Flyby.offset 0) σ / tally r t Flyby.mass σ

def drift (t : ℤ) :=
  let E := tally r t Flyby.mass 0
  let M := tally r t (Flyby.offset 0) 0
  (slope r t (Flyby.offset 0) * E - M * slope r t Flyby.mass) / E^2

def line (u v : ℤ) (σ : ℝ) := (center r v σ - center r u σ) / Flyby.separation u v
def direction (u v : ℤ) (σ : ℝ) := Real.arctan (line r u v σ)
def response (u v : ℤ) :=
  1 / (1 + line r u v 0 ^ 2) * ((drift r v - drift r u) / Flyby.separation u v)

def forward (t : ℤ) := 0 < tally r t Flyby.mass 0

theorem directionRate {u v : ℤ} (hu : forward r u) (hv : forward r v) :
    HasDerivAt (direction r u v) (response r u v) 0 := by
  have c (t : ℤ) (h : forward r t) : HasDerivAt (center r t) (drift r t) 0 :=
    (tallyRate r t (Flyby.offset 0)).div (tallyRate r t Flyby.mass) (ne_of_gt h)
  exact (Real.hasDerivAt_arctan (line r u v 0)).comp 0
    (((c v hv).sub (c u hu)).div_const (Flyby.separation u v))

structure Screens where
  a : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  start : depth r.origin < a
  incoming : a < c
  before : c < 0
  after : 0 < d
  outgoing : d < e

variable (p : Screens r)
def readable := forward r p.a ∧ forward r p.c ∧ forward r p.d ∧ forward r p.e

def inward (σ : ℝ) :=
  (direction r p.a p.c σ - direction r p.d p.e σ) -
  (direction r p.a p.c 0 - direction r p.d p.e 0)

def turn := response r p.a p.c - response r p.d p.e

/-- The complete finite first variation, with no assumption of a centered control. -/
theorem turnRate (h : readable r p) : HasDerivAt (inward r p) (turn r p) 0 :=
  ((directionRate r h.1 h.2.1).sub (directionRate r h.2.2.1 h.2.2.2)).sub_const _

theorem stable (h : readable r p) :
    ∀ᶠ σ : ℝ in 𝓝 0, 0 < tally r p.a Flyby.mass σ ∧ 0 < tally r p.c Flyby.mass σ ∧
      0 < tally r p.d Flyby.mass σ ∧ 0 < tally r p.e Flyby.mass σ := by
  have g (t : ℤ) (u : forward r t) := (tallyRate r t Flyby.mass).continuousAt.eventually
    (lt_mem_nhds u)
  exact (g _ h.1).and ((g _ h.2.1).and ((g _ h.2.2.1).and (g _ h.2.2.2)))

/-- A concrete geometry with the source midway between stations 2 and 3.
    Scale j sets longitudinal spacing. The impact 2b is independent. -/
def stations : Finset ℝ := {2,4,8,10}
def path (b : ℤ) (j : ℕ) : CubicSite := ![0,b-3*(j:ℤ),-b-3*(j:ℤ)]

theorem geometry (b : ℤ) (j : ℕ) :
    path b j 0 = 0 ∧ lateral (path b j) = 2*b ∧ depth (path b j) = -6*(j:ℤ) := by
  simp [path,lateral,depth]; omega

/-- There are arbitrarily large records with arbitrarily small positive pulse,
    one common patch, and matched positive peak readings straddling the source.
    The schedule may contain extra off-peak times. This does not assume net flow. -/
theorem matched {b : ℤ} (hb : 0 < b) (T : Finset ℝ) (ht : ∀ t ∈ T, 0 ≤ t)
    (hit : ∀ z ∈ stations, arrival z ∈ T) (N : ℕ) :
    ∀ᶠ m in atTop, ∀ᶠ j in atTop, ∀ᶠ a : ℝ in 𝓝[>] 0,
      ∃ r : Record, ∃ p : Screens r, r.j = j ∧ r.m = m ∧ r.N = N ∧
      r.amplitude = a ∧ r.origin = path b j ∧ lateral r.origin = 2*b ∧
      (∀ z ∈ stations, depth (r.origin + siteAt z j) ∈ ({p.a,p.c,p.d,p.e} : Finset ℤ)) ∧
      ∀ᶠ σ : ℝ in 𝓝 0, Stage1.FreelyEvolves Wave.tick (Stage2.history σ) ∧
        ∀ z ∈ stations, peak T j a z (run r.origin (incident r) a σ) := by
  have hz : ∀ z ∈ stations, 0 ≤ z := by
    intro z zz
    simp [stations] at zz
    rcases zz with rfl|rfl|rfl|rfl <;> norm_num
  filter_upwards [passage (path b) stations T hz ht hit (window stations T) (fun _ => Finset.Subset.refl _)]
    with m u
  filter_upwards [u,eventually_gt_atTop (0:ℕ)] with j v hj
  filter_upwards [v.filter_mono (nhdsGT_le_nhdsNE 0),self_mem_nhdsWithin] with a w ha
  have pos : 0 < a := ha
  obtain ⟨e,s,d⟩ := geometry b j
  let recd : Record := ⟨path b j,e,by rw [s];omega,window stations T j,j,m,a,pos.ne',N⟩
  let p : Screens recd := ⟨-4*j,-2*j,2*j,4*j,by change depth (path b j) < _; omega,
    by omega,by omega,by omega,by omega⟩
  refine ⟨recd,p,rfl,rfl,rfl,rfl,rfl,s,?_,?_⟩
  · intro z zz
    have add : depth (recd.origin + siteAt z j) = -6*(j:ℤ) + depth (siteAt z j) := by
      change depth (path b j + siteAt z j) = _
      rw [← d]
      simp [depth];ring
    rw [add]
    simp [stations] at zz
    have eq (k : ℕ) : depth (siteAt (2*k) j) = 2*(k:ℤ)*(j:ℤ) := by
      have g : PulseSpeed.sample (2*(k:ℝ)/2) j = k*j := by
        unfold PulseSpeed.sample
        rw [show 2*(k:ℝ)/2*j = ↑(k*j:ℕ) by push_cast;ring,Nat.floor_natCast]
      simp at g
      simp [depth,siteAt,g];ring
    have h1 := eq 1
    have h2 := eq 2
    have h4 := eq 4
    have h5 := eq 5
    norm_num at h1 h2 h4 h5
    rcases zz with rfl|rfl|rfl|rfl <;> simp only [p,Finset.mem_insert,Finset.mem_singleton] <;> omega
  · filter_upwards [w,point_histories] with σ h g
    exact ⟨g.1,h⟩

end LightDeflection.PopulatedFlight

