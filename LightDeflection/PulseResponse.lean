import LightDeflection.OpticalGain
noncomputable section
namespace LightDeflection.PulseResponse
open Filter Topology LeanEinstein LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.Joint
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1800000

/-- Coordinates for differentiating the two prescribed initial layers:
Ψ population, phase advance of Ψ, and χ radius, respectively. -/
abbrev Inputs := ℝ × ℝ × ℝ
def strength : Inputs := (1,0,0)
def clock : Inputs := (0,1,0)
def radiusInput : Inputs := (0,0,1)
def together : Inputs := (1,1,1)

def seed (u : Inputs) (n : ℕ) : Q :=
  ⟨fun i k => V2.clockAmplitude (pop u.1 i) (1/19) (Matter.load i u.2.1) n * haloDirection k,
   (Stage2.history u.2.2 n).chi⟩

/-- cross reads only layers 0 and 1. Later layers all follow the native
coupled update, including for the individual directional derivatives. -/
def pulse (r : Run) (u : Inputs) : History :=
  cross r.c (source r.a r.e r.A) (seed u)

theorem diagonal (r : Run) (s : ℝ) : pulse r (s • together) = lit r s := by
  have a : s • together = (s,s,s) := by simp [together]
  rw [a]
  rfl

theorem control (r : Run) : pulse r 0 = lit r 0 := rfl

theorem evolves (r : Run) (u : Inputs) : Stage1.FreelyEvolves Wave.tick (pulse r u) :=
  free _ _ _

/-- The input label for strength is fixed by the true point-source
population derivative, including the term at the origin. -/
theorem densityRate (i : CubicSite) :
    HasDerivAt (fun s => pop s i) (matterSlope i) 0 :=
  (allMatterRate i).congr_of_eventuallyEq (normMatter i).symm

theorem phaseUnit (i : CubicSite) :
    ∀ᶠ s : ℝ in 𝓝 0, Complex.normSq (V2.harmonicPhaseStep (1/19) (Matter.load i s)) = 1 := by
  have e : Matter.load i 0 = Matter.M := by simp [Matter.load,Matter.M,rad,pop,population,radius,K]
  have pos : 0 < V2.centeredPhaseRateSq (1/19) (Matter.load i 0) := by
    rw [e]; exact background_interior.2.2.2
  have h : ContinuousAt (fun s => V2.centeredPhaseRateSq (1/19) (Matter.load i s)) 0 := by
    unfold Matter.load rad pop population radius w V2.centeredPhaseRateSq
    fun_prop (disch := norm_num)
  filter_upwards [h.eventually (lt_mem_nhds pos)] with s hs
  exact (V2.harmonic_phase_step_laws _ _ hs.le).1

theorem seedPopulation (i : CubicSite) (n : ℕ) (u : Inputs) :
    ∀ᶠ s : ℝ in 𝓝 0, Complex.normSq ((seed (s • u) n).psi i 2) = pop (s*u.1) i := by
  have a : ContinuousAt (fun s : ℝ => s*u.2.1) 0 := by fun_prop
  have b : ContinuousAt (fun s : ℝ => s*u.1) 0 := by fun_prop
  have pos : 0 < pop 0 i := by
    simpa [pop,Stage2.population,radius,K] using background_interior.1
  have d := (densityRate i).continuousAt
  rw [ContinuousAt,zero_mul] at a b
  filter_upwards [a.eventually (phaseUnit i), b.eventually (d.eventually (lt_mem_nhds pos))] with s h g
  change Complex.normSq (V2.clockAmplitude (pop (s*u.1) i) (1/19) (Matter.load i (s*u.2.1)) n *
    haloDirection 2) = _
  simp only [V2.clockAmplitude,Complex.normSq_mul,map_pow,h,one_pow,one_mul]
  simp [haloDirection,basis,Complex.normSq_apply,← sq,Real.sq_sqrt g.le]

/- Variation.nextSmooth generalized from one to three real coordinates. -/
def smooth (x : Inputs → Q) :=
  (∀ i k, DifferentiableAt ℝ (fun s => (x s).chi i k) 0) ∧
  (∀ i k, DifferentiableAt ℝ (fun s => (x s).psi i k) 0)

private theorem areaSmooth {x : Inputs → Q} (h : smooth x) (i : CubicSite) (k : Fin 3) :
    DifferentiableAt ℝ (fun s => W (x s) i k) 0 := by
  obtain ⟨a,b⟩ := h
  fin_cases k <;> simp [W,wedge] <;> fun_prop

private theorem adjSmooth {x y : Inputs → C3}
    (a : ∀ k, DifferentiableAt ℝ (fun s => x s k) 0)
    (b : ∀ k, DifferentiableAt ℝ (fun s => y s k) 0) (k : Fin 3) :
    DifferentiableAt ℝ (fun s => adj (x s) (y s) k) 0 := by
  fin_cases k <;> simp [adj] <;> fun_prop

private theorem lapSmooth {x : Inputs → CubicSite → C3}
    (a : ∀ i k, DifferentiableAt ℝ (fun s => x s i k) 0) (i : CubicSite) (k : Fin 3) :
    DifferentiableAt ℝ (fun s => lap (x s) i k) 0 := by
  unfold lap scalarC19Laplacian
  fun_prop

private theorem densitySmooth {x : Inputs → C3}
    (h : ∀ k, DifferentiableAt ℝ (fun s => x s k) 0) :
    DifferentiableAt ℝ (fun s => density (x s)) 0 := by
  simp only [density,Complex.normSq_apply]
  fun_prop

set_option maxHeartbeats 1600000 in
private theorem nextSmooth {x y : Inputs → Q} (h : smooth x) (g : smooth y) :
    smooth (fun s => advance Wave.tick (x s) (y s)) := by
  have w := lapSmooth (x:=fun s => W (y s)) (areaSmooth g)
  have l := lapSmooth (x:=fun s => (y s).chi) g.1
  obtain ⟨ac,ap⟩ := h
  obtain ⟨bc,bp⟩ := g
  constructor <;> intro i k
  all_goals
    have c := densitySmooth (x:=fun s => (y s).chi i) (bc i)
    have p := densitySmooth (x:=fun s => (y s).psi i) (bp i)
  · have z := adjSmooth (x:=fun s => (y s).psi i) (y:=fun s => lap (W (y s)) i) (bp i) (w i) k
    simp only [advance,advanceRow,kickC,c3Add,c3ScaleReal]
    fun_prop
  · have z := adjSmooth (x:=fun s => (y s).chi i) (y:=fun s => lap (W (y s)) i) (bc i) (w i) k
    simp only [advance,advanceRow,kickP,c3Add,c3ScaleReal]
    fun_prop

theorem seedSmooth (n : ℕ) : smooth (fun u => seed u n) := by
  constructor
  · intro i k
    exact ((orbitSmooth n).1 i k).comp (0:Inputs) (by
      change DifferentiableAt ℝ (fun x : Inputs => x.2.2) 0
      fun_prop)
  · intro i k
    have pos : 0 < pop 0 i := by simpa [pop,Stage2.population,radius,K] using background_interior.1
    have band : 0 < V2.centeredPhaseRateSq (1/19) (Matter.load i 0) := by
      simpa [Matter.load,rad,pop,Stage2.population,radius,K] using background_interior.2.2.2
    have ht : DifferentiableAt ℝ (fun u : Inputs => Matter.load i u.2.1) 0 := by
      unfold Matter.load pop Stage2.population rad radius w
      fun_prop (disch := norm_num)
    have ht' : DifferentiableAt ℝ (fun u : Inputs => V2.centeredPhaseRateSq (1/19)
        (Matter.load i u.2.1)) 0 := by unfold V2.centeredPhaseRateSq; fun_prop
    have hq := ht'.sqrt band.ne'
    have hp : DifferentiableAt ℝ (fun u : Inputs => pop u.1 i) 0 := by
      unfold pop Stage2.population radius w
      fun_prop (disch := norm_num)
    have hr := hp.sqrt pos.ne'
    simp only [seed,V2.clockAmplitude,V2.harmonicPhaseStep,Complex.mk_eq_add_mul_I]
    fun_prop

theorem allLayers (r : Run) (n : ℕ) : smooth (fun u => pulse r u n) := by
  have start (m : ℕ) : smooth (fun u => Dynamic.join r.c (source r.a r.e r.A m) (seed u m)) := by
    obtain ⟨c,p⟩ := seedSmooth m
    constructor <;> intro i k <;> by_cases h : depth i ≤ r.c <;> simp [Dynamic.join,h] <;>
      first | exact c i k | exact p i k
  induction n using Nat.twoStepInduction with
  | zero => exact start 0
  | one => exact start 1
  | more n u v => exact nextSmooth (x:=fun s => pulse r s n) (y:=fun s => pulse r s (n+1)) u v


def excitation (r : Run) (n : ℕ) (i : CubicSite) (u : Inputs) :=
  Carrier.amp (pulse r u) (n+2) i -
  (2 * Carrier.amp (pulse r u) (n+1) i - Carrier.amp (pulse r u) n i)

theorem nativeKick (r : Run) (n : ℕ) (i : CubicSite) (u : Inputs) :
    excitation r n i u =
      (Wave.tick:ℂ)^2 * (Carrier.forcing (pulse r u (n+1)) i +
        2*bonds i (fun l => (pulse r u (n+1)).chi l 0)) := by
  unfold excitation Carrier.amp
  rw [forced (evolves r u) n]
  simp only [advance,advanceRow,Carrier.kickSplit,add_sub_cancel_left]

theorem smoothKick (r : Run) (n : ℕ) (i : CubicSite) :
    DifferentiableAt ℝ (excitation r n i) 0 :=
  ((allLayers r (n+2)).1 i 0).sub ((((allLayers r (n+1)).1 i 0).const_mul 2).sub
    ((allLayers r n).1 i 0))

def channel (r : Run) (u : Inputs) : Modes.Field := fun n i =>
  fderiv ℝ (excitation r n i) 0 u

theorem alongInput (r : Run) (n : ℕ) (i : CubicSite) (u : Inputs) :
    HasDerivAt (fun s : ℝ => excitation r n i (s • u)) (channel r u n i) 0 := by
  have a : HasDerivAt (fun s : ℝ => s • u) u 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const u
  have b : HasFDerivAt (excitation r n i) (fderiv ℝ (excitation r n i) 0) ((0:ℝ) • u) := by
    rw [zero_smul]; exact (smoothKick r n i).hasFDerivAt
  exact b.comp_hasDerivAt 0 a

theorem allForces (r : Run) : OpticalReflection.sensitivity r = channel r together := by
  funext n i
  have e : (fun s : ℝ => excitation r n i (s • together)) =
      (fun s => OpticalReflection.drive r s n i) := by
    funext s
    unfold excitation
    rw [diagonal]
    change OpticalReflection.wave r s (n+2) i -
      (2 * OpticalReflection.wave r s (n+1) i - OpticalReflection.wave r s n i) = _
    rw [OpticalReflection.evolveStep,add_sub_cancel_left]
  unfold OpticalReflection.sensitivity
  rw [← e,(alongInput r n i together).deriv]

theorem channelAdd (r : Run) (u v : Inputs) :
    channel r (u+v) = channel r u + channel r v := by
  funext n i
  simp only [channel,map_add,Pi.add_apply]

theorem parts : together = strength + PulseResponse.clock + radiusInput := by
  simp [together,strength,PulseResponse.clock,radiusInput]

def feedback (r : Run) := channel r PulseResponse.clock - SharedShear.phase r

theorem remaining (r : Run) :
    SharedShear.leftOver r = channel r strength + feedback r + channel r radiusInput := by
  have h := SharedShear.actual r
  rw [allForces,parts,channelAdd,channelAdd] at h
  apply add_left_cancel (a := SharedShear.phase r)
  rw [← h,feedback]
  abel

theorem readAdd (a : Sample) (F G : Modes.Field) :
    SharedShear.readout a (F+G) = SharedShear.readout a F + SharedShear.readout a G := by
  have h : F + G = ClockBend.mix 1 F G := by funext n i; simp [ClockBend.mix]
  rw [h,ClockBend.combine,one_mul]

def turn (a : Sample) (u : Inputs) := SharedShear.readout a (channel a.x.j u)

theorem split (a : Sample) :
    Accumulated.light a = turn a strength + turn a PulseResponse.clock + turn a radiusInput := by
  have h : Accumulated.light a = SharedShear.readout a (OpticalReflection.sensitivity a.x.j) := rfl
  rw [h,allForces,parts,channelAdd,channelAdd,readAdd,readAdd]
  rfl

theorem physical (a : Sample) {n : ℕ} (h : Ranging.Aligned a n) (ω : ℝ) :
    Release.conversion n * optical a ω =
      (1 / Real.sqrt 2) * (turn a strength + turn a PulseResponse.clock + turn a radiusInput) := by
  rw [Accumulated.lightLaw a h,← mul_assoc,Passage.units a h,split]

def bound (a : Sample) :=
  Real.sqrt (Accumulated.totalCost a (Accumulated.fieldBudget a.x) *
    Accumulated.totalCost a (SharedShear.budget a.x (channel a.x.j radiusInput)))

theorem radiusBound (a : Sample) : |turn a radiusInput| ≤ bound a := by
  have e := (((SharedShear.spanEstimate a.incoming (channel a.x.j radiusInput)).diff
      (SharedShear.spanEstimate a.outgoing (channel a.x.j radiusInput))).scale (a.x.b:ℝ)).product
  exact (Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt e)

theorem measuredPhase (i : CubicSite) (hi : i ≠ 0) :
    (∀ᶠ s : ℝ in 𝓝 0, V2.harmonicPhaseStep (1/19) (Matter.load i s) =
      (⟨Matter.turn i s,Matter.pitch i s⟩ : ℂ)) ∧
    Matter.turn i 0 * deriv (Matter.pitch i) 0 - Matter.pitch i 0 * deriv (Matter.turn i) 0 =
      ChargeReversal.spin i :=
  ⟨Matter.rotorMatch i, ChargeReversal.rotorDerivative i hi⟩

def field (r : Run) (u : Inputs) (s : ℝ) := Carrier.amp (pulse r (s • u))

theorem baseline (r : Run) (u : Inputs) : field r u 0 = OpticalReflection.wave r 0 := by
  rw [field,zero_smul,control]; rfl

/-- The telescope of OpticalReflection.response along an individual input.
The initial transverse signal is fixed even though the axial seed changes. -/
theorem response (r : Run) (u : Inputs) (n : ℕ) (i : CubicSite) :
    HasDerivAt (fun s => field r u s n i) (twiceSummed (channel r u) n i) 0 := by
  have reg (k : ℕ) : DifferentiableAt ℝ (fun s => field r u s k i) 0 := by
    have h : DifferentiableAt ℝ (fun s : ℝ => s • u) 0 := by fun_prop
    have a : DifferentiableAt ℝ (fun z => Carrier.amp (pulse r z) k i) ((0:ℝ) • u) := by
      rw [zero_smul]
      exact (allLayers r k).1 i 0
    exact a.comp 0 h
  let x := fun k => deriv (fun s => field r u s k i) 0
  have start (k : ℕ) (h : k = 0 ∨ k = 1) : x k = 0 := by
    have e : (fun s => field r u s k i) = fun _ : ℝ => field r u 0 k i := by
      funext s
      rcases h with rfl|rfl <;> by_cases g : depth i ≤ r.c <;>
        simp [field,Carrier.amp,pulse,cross,evolve,Dynamic.join,g,seed,
          (gravityAxial (s * u.2.2) 0 i).1,(gravityAxial (s * u.2.2) 1 i).1,
          (gravityAxial 0 0 i).1,(gravityAxial 0 1 i).1]
    unfold x
    rw [e,deriv_const]
  have v (k : ℕ) : x (k+1) - x k = ∑ m ∈ Finset.range k, channel r u m i := by
    induction k with
    | zero => simp [start 0 (.inl rfl),start 1 (.inr rfl)]
    | succ k ih =>
      have d := (reg (k+2)).hasDerivAt.fun_sub
        (((reg (k+1)).hasDerivAt.const_mul 2).fun_sub (reg k).hasDerivAt)
      have st : channel r u k i = x (k+2) - (2*x (k+1) - x k) :=
        (alongInput r k i u).unique d
      rw [Finset.sum_range_succ,← ih,st]; ring
  have e : twiceSummed (channel r u) n i = x n := by
    cases n with
    | zero => simp [twiceSummed,start 0 (.inl rfl)]
    | succ n =>
      simp only [twiceSummed,Nat.add_sub_cancel,← v]
      have t := Finset.sum_range_sub (fun k => x (k+1)) n
      simpa only [start 1 (.inr rfl),sub_zero] using t
  rw [e]
  exact (reg n).hasDerivAt

/-- This is a derivative of the accumulated signed moment of the evolving
field itself. Mirrored common motion cancels separately in every channel. -/
theorem detector (x : Shot) (u : Inputs) (t : ℤ) :
    HasDerivAt (fun s => Modes.moment (OpticalReflection.screen x) x.b x.N t (field x.j u s) /
        Carrier.net x.j 0 x.N t mass)
      (SharedShear.screenAt x (channel x.j u) t) 0 := by
  let g := twiceSummed (channel x.j u)
  have d (n i) : HasDerivAt (fun s => evenPart x.b (field x.j u s) n i)
      (evenPart x.b g n i) 0 :=
    ((response x.j u n i).fun_add (response x.j u n (mirror x.b i))).div_const 2
  have k := OpticalReflection.scanSlope (f:=fun s => evenPart x.b (field x.j u s)) d
    (OpticalReflection.screen x) x.b x.N t
  have z : (fun s => Modes.moment (OpticalReflection.screen x) x.b x.N t
      (evenPart x.b (field x.j u s))) = fun _ : ℝ => (0 : ℝ) := by
    funext s
    apply parityZero (OpticalReflection.screenSym x) x.N t
    left
    funext n i
    simp [reflectedField,evenPart,twice,add_comm]
  rw [baseline,OpticalReflection.control,z] at k
  have vanish := k.unique (hasDerivAt_const _ _)
  have a : twiceSummed (oddPart x.b (channel x.j u)) = oddPart x.b g := by
    funext n i
    simp only [g,twiceSummed,oddPart,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_sub_distrib]
  have b : twiceSummed (channel x.j u) =
      evenPart x.b g + twiceSummed (oddPart x.b (channel x.j u)) := by
    rw [a]
    funext n i
    simp only [Pi.add_apply,evenPart,oddPart,g]
    ring
  have w := OpticalReflection.scanSlope (f:=field x.j u) (response x.j u)
    (OpticalReflection.screen x) x.b x.N t
  rw [baseline,b,OpticalReflection.scanAdd,vanish,zero_add] at w
  unfold SharedShear.screenAt
  rw [← Accumulated.transpose]
  exact w.div_const _

def pair (a : Sample) := turn a strength + turn a PulseResponse.clock

theorem interval (a : Sample) :
    pair a - bound a ≤ Accumulated.light a ∧ Accumulated.light a ≤ pair a + bound a := by
  rw [split]
  unfold pair
  obtain ⟨lo,hi⟩ := abs_le.mp (radiusBound a)
  rw [sub_eq_add_neg]
  exact ⟨add_le_add_right lo _,add_le_add_right hi _⟩

theorem lowerLimit {ι : Type} {l : Filter ι} [l.NeBot] {p : ι → Sample} {mesh : ι → ℕ}
    {ω : ι → ℝ} {L δ : ℝ} (align : ∀ᶠ i in l, Ranging.Aligned (p i) (mesh i))
    (margin : ∀ᶠ i in l, δ ≤ pair (p i) - bound (p i))
    (limit : Tendsto (fun i => Release.conversion (mesh i) * optical (p i) (ω i)) l (𝓝 L)) :
    (1 / Real.sqrt 2) * δ ≤ L := by
  apply ge_of_tendsto limit
  filter_upwards [align,margin] with i h m
  rw [physical _ h,← split]
  exact mul_le_mul_of_nonneg_left (m.trans (interval _).1) (by positivity)

section
open LightDeflection.Accumulated
set_option maxHeartbeats 250000

/-- Summation by parts over every kick of a directed bond. Even an exact
return to zero impulse leaves the intermediate correlations. -/
theorem historySum (x y F : Accumulated.Trace) (N : ℕ) :
    (∑ k ∈ Finset.range (N+1), dotR (weight x y (N+1) k) (F k)) =
      dotR (y (N+1) - x (N+2)) (impulse F (N+1)) +
        ∑ k ∈ Finset.range N, dotR (2 * side y (k+1) - terminal x y (N+1)) (impulse F (k+1)) := by
  let w := weight x y (N+1)
  let h := fun k => dotR (w k) (impulse F k)
  have e (k : ℕ) : dotR (w k) (F k) =
      (h (k+1) - h k) + dotR (2 * side y (k+1) - terminal x y (N+1)) (impulse F (k+1)) := by
    rw [← Accumulated.weightStep]
    simp only [h,w,impulseStep,dotR,star_add,sub_mul,mul_add,Complex.add_re,Complex.sub_re]
    ring
  change (∑ k ∈ Finset.range (N+1), dotR (w k) (F k)) = _
  rw [Finset.sum_range_succ,Finset.sum_congr (show Finset.range N = Finset.range N from rfl) (fun k _ => e k),
    Finset.sum_add_distrib,Finset.sum_range_sub]
  have a : h 0 = 0 := by simp [h,impulse,dotR]
  rw [a,sub_zero,add_right_comm]
  unfold h w
  rw [lastWeight,impulseStep F N]
  simp [dotR,mul_add]

theorem pulseBond (r : Run) (b : ℤ) (u : Inputs) (N : ℕ) (i j : CubicSite) :
    let f := OpticalReflection.wave r 0
    let F := oddPart b (channel r u)
    action f F (N+1) i j =
      dotR (f (N+1) j - f (N+2) i) (impulse (Accumulated.trace F i) (N+1)) +
      ∑ k ∈ Finset.range N,
        dotR (2 * side (Accumulated.trace f j) (k+1) - terminal (Accumulated.trace f i) (Accumulated.trace f j) (N+1))
          (impulse (Accumulated.trace F i) (k+1)) :=
  historySum (Accumulated.trace (OpticalReflection.wave r 0) i) (Accumulated.trace (OpticalReflection.wave r 0) j)
    (Accumulated.trace (oddPart b (channel r u)) i) N

end

end LightDeflection.PulseResponse
