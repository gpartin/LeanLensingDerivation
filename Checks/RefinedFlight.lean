import Checks.FlightAudit
import LightDeflection.SharedRange
import LightDeflection.LaunchScores
import LeanMaxwellDerivation.Sampling
noncomputable section
namespace LightDeflection.RefinedFlight
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.PulseFlyby (Flight)
open LightDeflection.FlightAudit (LateControl)
set_option maxHeartbeats 950000
/-- Directly evaluate the two prepared layers of the actual splice. -/
theorem seed (j i : CubicSite) (s : ℝ) (hi : i ∈ tandem j)
    (n : ℕ) (hn : n = 0 ∨ n = 1) :
    (lit (Modes.setup j) s n).chi i 0 =
      (beam exampleLaunch (Real.pi/3) n).chi i 0 := by
  have le : depth i ≤ depth j := by
    rcases Finset.mem_insert.mp hi with h|h
    · rw [h]
    · rw [Finset.mem_singleton.mp h,retreat]; omega
  rcases hn with rfl|rfl <;>
    simp [lit,Modes.setup,pair,packet,cross,evolve,Dynamic.join,source,prepared,le,hi]

def delta (q : History) (j : CubicSite) :=
  Complex.normSq ((q 0).chi j 0 - (q 1).chi j 0)

def spanSq (q : History) (j : CubicSite) :=
  Complex.normSq ((q 0).chi j 0 - (q 0).chi (back j) 0)

theorem chord (x y : ℝ) :
    Complex.normSq (Wave.carrier (mode exampleLaunch) x 0 -
      Wave.carrier (mode exampleLaunch) y 0) = 2 * (1 - Real.cos (x-y)) := by
  simp [Wave.carrier,Wave.profile,Wave.tangent,mode,exampleLaunch,
    Complex.normSq_apply,Real.cos_sub]
  linear_combination Real.sin_sq_add_cos_sq x + Real.sin_sq_add_cos_sq y

theorem timeChord (j : CubicSite) (e : ℝ) :
    delta (beam exampleLaunch e) j =
      2 * (1 - Real.cos (Wave.phaseStep Dynamic.direction e)) := by
  change Complex.normSq (Wave.carrier (mode exampleLaunch) (waveAngle e 0 j) 0 -
    Wave.carrier (mode exampleLaunch) (waveAngle e 1 j) 0) = _
  rw [chord]
  simp [waveAngle]

theorem spaceChord (j : CubicSite) (e : ℝ) :
    spanSq (beam exampleLaunch e) j = 2 * (1 - Real.cos (2*e)) := by
  change Complex.normSq (Wave.carrier (mode exampleLaunch) (waveAngle e 0 j) 0 -
    Wave.carrier (mode exampleLaunch) (waveAngle e 0 (nb j 14)) 0) = _
  rw [chord,angleDiff,show Dynamic.forward 14 = 2 by norm_num [Dynamic.forward, show c19Coord 1 14 = -1 by decide, show c19Coord 2 14 = -1 by decide],mul_comm e]

theorem locked (j : CubicSite) (s : ℝ) :
    delta (lit (Modes.setup j) s) j = 22/361 ∧
    spanSq (lit (Modes.setup j) s) j = 3 := by
  have a := seed j j s (by simp [tandem])
  have c := seed j (back j) s (by simp [tandem])
  constructor
  · unfold delta
    rw [a 0 (.inl rfl),a 1 (.inr rfl)]
    change delta (beam exampleLaunch (Real.pi/3)) j = _
    rw [timeChord,Wave.phase_exact]
    change (1/19 : ℝ)^2 * Modes.symbol (Real.pi/3) = _
    rw [Modes.launchSymbol]
    norm_num
  · unfold spanSq
    rw [a 0 (.inl rfl),c 0 (.inl rfl)]
    change spanSq (beam exampleLaunch (Real.pi/3)) j = _
    rw [spaceChord,Real.cos_two_mul,Real.cos_pi_div_three]
    norm_num

/-- A fixed physical carrier in the pinned Maxwell sampling convention. -/
theorem sampled (j : ℕ → CubicSite) {h : ℕ → ℝ} (hz : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => delta (beam exampleLaunch (h n)) (j n)) atTop (𝓝 0) ∧
    Tendsto (fun n => spanSq (beam exampleLaunch (h n)) (j n)) atTop (𝓝 0) := by
  have a := (Wave.phase_derivative Dynamic.direction).continuousAt.tendsto.comp hz
  rw [Wave.step_zero] at a
  constructor
  · simp_rw [timeChord]
    simpa [Function.comp_def] using ((((Real.continuous_cos.tendsto _).comp a).const_sub 1).const_mul 2)
  · simp_rw [spaceChord]
    simpa [Function.comp_def] using ((((Real.continuous_cos.tendsto _).comp (hz.const_mul 2)).const_sub 1).const_mul 2)

/-- Even if the mesh changes the site and source, neither measured chord
approaches the corresponding fixed-frequency Maxwell chord. -/
theorem mismatch (j : ℕ → CubicSite) (s : ℕ → ℝ)
    {h : ℕ → ℝ} (hz : Tendsto h atTop (𝓝 0)) :
    ∀ᶠ n in atTop,
      delta (beam exampleLaunch (h n)) (j n) + 11/361 <
        delta (lit (Modes.setup (j n)) (s n)) (j n) ∧
      spanSq (beam exampleLaunch (h n)) (j n) + 3/2 <
        spanSq (lit (Modes.setup (j n)) (s n)) (j n) := by
  obtain ⟨u,v⟩ := sampled j hz
  filter_upwards [u.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<11/361)),
    v.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<3/2))] with n p q
  rw [(locked _ _).1,(locked _ _).2]
  constructor <;> linarith only [p,q]

/-- No finite local bound on change per unit time survives as the
two preparation layers get closer, for any positive time spacing. -/
theorem unbounded (j : ℕ → CubicSite) (s : ℕ → ℝ)
    {dt : ℕ → ℝ} (pos : ∀ n, 0 < dt n) (hz : Tendsto dt atTop (𝓝 0)) :
    Tendsto (fun n => delta (lit (Modes.setup (j n)) (s n)) (j n) / (dt n)^2)
      atTop atTop := by
  apply tendsto_atTop.2
  intro M
  have z := (hz.pow 2).const_mul M
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at z
  filter_upwards [z.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<22/361))] with n hn
  rw [(locked _ _).1]
  exact (le_div_iff₀ (pow_pos (pos n) 2)).mpr hn.le

/-- The odd subdivision 6n+1 preserves integer sites, the half-integer
receiver positions, and the pi/3 launch phase modulo a whole turn. -/
def mulN (n : ℕ) := 6*n+1
def mesh (n : ℕ) := PulseSpeed.mesh (mulN n)
def site (j : CubicSite) (n : ℕ) : CubicSite := fun k => (mulN n:ℤ)*j k
def planeAt (n : ℕ) (t : ℤ) := (mulN n:ℤ)*t - 3*(n:ℤ)

theorem growing : Tendsto mulN atTop atTop :=
  tendsto_atTop_mono (fun n => by change n ≤ 6*n+1; omega) tendsto_id

theorem meshPos (n : ℕ) : 0 < mesh n := by
  unfold mesh PulseSpeed.mesh mulN
  positivity

theorem fine : Tendsto mesh atTop (𝓝[≠] 0) := PulseSpeed.meshSmall.comp growing

theorem meshMul (n : ℕ) : mesh n * (mulN n:ℝ) = 1 := by
  unfold mesh PulseSpeed.mesh
  exact inv_mul_cancel₀ (by unfold mulN; positivity)

theorem fixedSite (j : CubicSite) (n : ℕ) (k : Fin 3) :
    mesh n * (site j n k:ℝ) = (j k:ℝ) := by
  unfold site
  push_cast
  rw [← mul_assoc,meshMul,one_mul]

theorem fixedPlane (n : ℕ) (t : ℤ) :
    mesh n * ((planeAt n t:ℝ)-1/2) = (t:ℝ)-1/2 := by
  have eq : ((planeAt n t:ℝ)-1/2) = (mulN n:ℝ)*((t:ℝ)-1/2) := by
    unfold planeAt mulN
    push_cast
    ring
  rw [eq,← mul_assoc,meshMul,one_mul]

theorem lat (j : CubicSite) (n : ℕ) :
    lateral (site j n) = (mulN n:ℤ) * lateral j := by
  simp [site,lateral,mul_sub]

theorem dep (j : CubicSite) (n : ℕ) :
    depth (site j n) = (mulN n:ℤ) * depth j := by
  simp [site,depth,mul_add]

theorem planeOrder (n : ℕ) : StrictMono (planeAt n) := by
  intro t u h
  unfold planeAt
  exact sub_lt_sub_right (mul_lt_mul_of_pos_left h (by unfold mulN; positivity)) _

/-- Dilate one fixed flight, without changing its launch mask or pitch. -/
def flight (f : Flight) (j : CubicSite) (hj : f.b = lateral j) (n : ℕ) : Flight where
  run := Modes.setup (site j n)
  b := lateral (site j n)
  sym := tandemSymmetry _
  side := by rw [lat,← hj]; exact mul_pos (by unfold mulN; positivity) f.side
  a := planeAt n f.a
  c := planeAt n f.c
  d := planeAt n f.d
  e := planeAt n f.e
  incoming := planeOrder n f.incoming
  before := lt_of_lt_of_le (planeOrder n f.before) (by simp [planeAt])
  after := lt_of_lt_of_le (show 0 < planeAt n 1 by unfold planeAt mulN; omega)
    ((planeOrder n).monotone (by have := f.after; omega))
  outgoing := planeOrder n f.outgoing

theorem impact (f : Flight) (j : CubicSite) (hj : f.b = lateral j) (n : ℕ) :
    mesh n * ((flight f j hj n).b:ℝ) = (f.b:ℝ) := by
  change mesh n * (lateral (site j n):ℝ) = _
  rw [lat,← hj]
  push_cast
  rw [← mul_assoc,meshMul,one_mul]

def cut (n : ℕ) (T : ℝ) := PulseSpeed.sample (T/Receiver.firstGap) (mulN n)

theorem cutMono (n : ℕ) : Monotone (cut n) := by
  intro t u h
  apply Nat.floor_mono
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h Receiver.firstGapPos.le)
    (Nat.cast_nonneg _)

theorem timed (i : ℕ → CubicSite) {T : ℝ} (ht : 0 ≤ T) :
    Tendsto (fun n => mesh n * Receiver.watch (Stage2.history 0) (i n) (cut n T)) atTop (𝓝 T) := by
  have p := Receiver.firstGapPos
  have t := ((PulseSpeed.sampleLimit (div_nonneg ht p.le)).comp growing).mul_const Receiver.firstGap
  rw [div_mul_cancel₀ _ p.ne'] at t
  simp_rw [Ranging.uniformWatch,← mul_assoc]
  exact t

/-- Keep the absolute carrier phase as well as the relative phase.
The integer 6n+1 gives the original launch depth plus whole periods. -/
theorem samePhase {u v : CubicSite} {m : ℤ} (h : depth u = depth v + 6*m)
    (n : ℕ) :
    (beam exampleLaunch (Real.pi/3) n).chi u 0 =
      (beam exampleLaunch (Real.pi/3) n).chi v 0 := by
  have a (i : CubicSite) : waveAngle (Real.pi/3) n i =
      Real.pi/3 * (depth i:ℝ) - n * Wave.phaseStep Dynamic.direction (Real.pi/3) := by
    simp [waveAngle,LeanDirac.latticePhase,Fin.sum_univ_three,Wave.scale,
      Dynamic.direction,depth]
    ring
  have e : waveAngle (Real.pi/3) n u =
      waveAngle (Real.pi/3) n v + m * (2*Real.pi) := by
    rw [a,a,h]
    push_cast
    ring
  change Wave.carrier (mode exampleLaunch) (waveAngle (Real.pi/3) n u) 0 =
    Wave.carrier (mode exampleLaunch) (waveAngle (Real.pi/3) n v) 0
  rw [e]
  simp [Wave.carrier,Wave.profile,Wave.tangent,Real.cos_add_int_mul_two_pi,
    Real.sin_add_int_mul_two_pi]

theorem exactSeed (j : CubicSite) (n : ℕ) (s r : ℝ)
    (k : ℕ) (hk : k = 0 ∨ k = 1) :
    let u := site j n
    (lit (Modes.setup u) s k).chi u 0 = (lit (Modes.setup j) r k).chi j 0 ∧
    (lit (Modes.setup u) s k).chi (back u) 0 = (lit (Modes.setup j) r k).chi (back j) 0 := by
  dsimp only
  have e : depth (site j n) = depth j + 6*((n:ℤ)*depth j) := by
    rw [dep]
    unfold mulN
    push_cast
    ring
  constructor
  · rw [seed _ _ _ (by simp [tandem]) _ hk,seed j j _ (by simp [tandem]) _ hk]
    exact samePhase e _
  · rw [seed _ _ _ (by simp [tandem]) _ hk,seed j (back j) _ (by simp [tandem]) _ hk]
    exact samePhase (m:=(n:ℤ)*depth j) (by rw [retreat,retreat,e]; ring) _

theorem width (j : CubicSite) :
    Tendsto (fun n => mesh n * ((depth (site j n):ℝ) - depth (back (site j n)))) atTop (𝓝 0) := by
  have w : Tendsto mesh atTop (𝓝 0) := fine.mono_right nhdsWithin_le_nhds
  simpa [retreat] using w.mul_const 2

/-- Refining the phase as in Maxwell yields the same finite frequency,
while the locked phase has a fixed nonzero time increment. -/
theorem frequency :
    Tendsto (fun n => Wave.phaseStep Dynamic.direction (mesh n) / (mesh n * Wave.tick))
      atTop (𝓝 (Wave.freq Dynamic.direction)) :=
  (Wave.frequency_limit Dynamic.direction).comp fine

theorem clockDiverges (j : CubicSite) (s : ℕ → ℝ) :
    Tendsto (fun n => delta (lit (Modes.setup (site j n)) (s n)) (site j n) /
      (mesh n * Receiver.firstGap)^2) atTop atTop := by
  have w : Tendsto mesh atTop (𝓝 0) := fine.mono_right nhdsWithin_le_nhds
  exact unbounded _ _ (fun n => mul_pos (meshPos n) Receiver.firstGapPos)
    (by simpa using w.mul_const Receiver.firstGap)

open LeanEinstein.Stage2
open scoped LeanEinstein.Stage2

/-- Same radial coordinate and the same optical lens strength. -/
theorem fixedRadius (j : CubicSite) (n : ℕ) :
    mesh n * latticeRadius (site j n) = latticeRadius j := by
  have e : (mesh n * latticeRadius (site j n))^2 = latticeRadius j ^ 2 := by
    rw [mul_pow,PulseDistance.normSq,PulseDistance.normSq,mul_add,mul_add,
      ← mul_pow,← mul_pow,← mul_pow,fixedSite,fixedSite,fixedSite]
  nlinarith [lattice_radius_nonnegative j,
    mul_nonneg (meshPos n).le (lattice_radius_nonnegative (site j n))]

theorem sameLens (j : CubicSite) (p : 0 < latticeRadius j) (k : ℕ) :
    Tendsto (fun n => deriv (fun σ => relativeDent (σ / mesh n) k (site j n)) 0)
      atTop (𝓝 (mu / latticeRadius j)) := by
  exact continuum_point k mesh (site j) meshPos (fine.mono_right nhdsWithin_le_nhds) p
    (by simp_rw [fixedRadius]; exact tendsto_const_nhds)

/-- A necessary test for sampling any physically continuous waveform:
the two coalescing times give the same field at the same launch point.
An arbitrary common phase need not be fixed to state the stronger jump test. -/
theorem noCommonValue (j : ℕ → CubicSite) (s : ℕ → ℝ) (z : ℂ)
    (p : Tendsto (fun n => (lit (Modes.setup (j n)) (s n) 0).chi (j n) 0) atTop (𝓝 z))
    (q : Tendsto (fun n => (lit (Modes.setup (j n)) (s n) 1).chi (j n) 0) atTop (𝓝 z)) :
    False := by
  have e := (p.sub q).norm.pow 2
  rw [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] at e
  have a : Tendsto (fun n => delta (lit (Modes.setup (j n)) (s n)) (j n)) atTop (𝓝 0) := by
    simpa only [delta,Complex.normSq_eq_norm_sq] using e
  simp_rw [(locked _ _).1] at a
  have b := tendsto_nhds_unique a tendsto_const_nhds
  norm_num at b

/-- No continuous physical-time trace, even allowing sampling errors
tending to zero. This fails at the launch, before the encounter. -/
theorem noTrace (j : ℕ → CubicSite) (s : ℕ → ℝ) {dt : ℕ → ℝ}
    (small : Tendsto dt atTop (𝓝 0)) (g : ℝ → ℂ) (c : ContinuousAt g 0)
    (first : Tendsto (fun n => (lit (Modes.setup (j n)) (s n) 0).chi (j n) 0 - g 0)
      atTop (𝓝 0))
    (next : Tendsto (fun n => (lit (Modes.setup (j n)) (s n) 1).chi (j n) 0 - g (dt n))
      atTop (𝓝 0)) : False := by
  apply noCommonValue j s (g 0)
  · simpa using first.add_const (g 0)
  · simpa [Function.comp_def] using next.add (c.tendsto.comp small)

/-- This is the physical continuity test at the actual first two clock readings.
No optical ratio or long-time convergence is part of this definition. -/
def sampledTrace (f : ℕ → Flight) (j : ℕ → CubicSite) (s : ℕ → ℝ) (dt : ℕ → ℝ) :=
  ∃ g : ℝ → ℂ, ContinuousAt g 0 ∧
    Tendsto (fun n => (lit (f n).run (s n) 0).chi (j n) 0 - g 0) atTop (𝓝 0) ∧
    Tendsto (fun n => (lit (f n).run (s n) 1).chi (j n) 0 - g (dt n)) atTop (𝓝 0)

/-- The simultaneous request fails for a fixed continuous Maxwell input.
This does not negate LateControl on its own. -/
theorem incompatible (f : Flight) (j : CubicSite) (hj : f.b = lateral j)
    (s : ℕ → ℝ) :
    ¬ sampledTrace (flight f j hj) (site j) s (fun n => mesh n * Receiver.firstGap) := by
  rintro ⟨g,c,u,v⟩
  have w : Tendsto mesh atTop (𝓝 0) := fine.mono_right nhdsWithin_le_nhds
  exact noTrace (site j) s (dt:=fun n => mesh n * Receiver.firstGap)
    (by simpa using w.mul_const Receiver.firstGap) g c u v

/-- The same input flight at the coarsest scale. -/
theorem origin (f : Flight) (j : CubicSite) (hj : f.b = lateral j)
    (run : f.run = Modes.setup j) : flight f j hj 0 = f := by
  have e : site j 0 = j := by funext k; simp [site,mulN]
  cases f
  simp only [flight,e,planeAt,mulN] at *
  simp [run]
  exact hj.symm

theorem fixedSeparation (n : ℕ) (t u : ℤ) :
    mesh n * Flyby.separation (planeAt n t) (planeAt n u) = Flyby.separation t u := by
  unfold Flyby.separation
  linear_combination fixedPlane n u - fixedPlane n t

/-- The denominator in the source derivative cancels the refinement
of each receiver span, independently of the values recorded. -/
theorem rescale (f : Flight) (j : CubicSite) (hj : f.b = lateral j)
    (n : ℕ) (g : ℤ → ℝ) :
    PulseFlyby.project (flight f j hj n) g / mesh n =
      PulseFlyby.project f (fun t => g (planeAt n t)) := by
  simp only [PulseFlyby.project,flight,sub_div,div_div]
  rw [mul_comm _ (mesh n),fixedSeparation,mul_comm _ (mesh n),fixedSeparation]

def changes (f : Flight) (j : CubicSite) (hj : f.b = lateral j)
    (T U : ℝ) (n : ℕ) (t : ℤ) :=
  FlightAudit.late (flight f j hj n) (cut n T) (cut n U - cut n T) (planeAt n t)

theorem exactChange (f : Flight) (j : CubicSite) (hj : f.b = lateral j)
    (b T U : ℝ) (n : ℕ) (tu : T ≤ U)
    (early : PulseFlyby.measurable (flight f j hj n) (cut n T))
    (late : PulseFlyby.measurable (flight f j hj n) (cut n U)) :
    FlightAudit.scaled (flight f j hj) cut mesh b U n -
      FlightAudit.scaled (flight f j hj) cut mesh b T n =
        (b/mu) * PulseFlyby.project f (changes f j hj T U n) := by
  rw [FlightAudit.lateEq T U n (cutMono n tu) early late,rescale]
  rfl

/-- The exact residual for the singular family. The old center and new
energy remain inside changes. The ceiling on the signed projection is
independent of n, with no assumption of a refined turn at fixed T. -/
theorem lateCriterion (f : Flight) (j : CubicSite) (hj : f.b = lateral j) (b : ℝ) :
    LateControl (flight f j hj) cut mesh b ↔
      ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T → ∀ U : ℝ, T ≤ U →
        ∀ᶠ n in atTop,
          PulseFlyby.measurable (flight f j hj n) (cut n T) ∧
          PulseFlyby.measurable (flight f j hj n) (cut n U) ∧
          |(b/mu) * PulseFlyby.project f (changes f j hj T U n)| < ε := by
  constructor
  · intro k ε e
    obtain ⟨S,p,h⟩ := k ε e
    refine ⟨S,p,fun T hT U u => ?_⟩
    filter_upwards [h T hT U u] with n hn
    have w := hn.2.2.2
    rw [rescale] at w
    exact ⟨hn.2.1,hn.2.2.1,w⟩
  · intro k ε e
    obtain ⟨S,p,h⟩ := k ε e
    refine ⟨S,p,fun T hT U u => ?_⟩
    filter_upwards [h T hT U u] with n hn
    refine ⟨cutMono n u,hn.1,hn.2.1,?_⟩
    rw [rescale]
    exact hn.2.2


end LightDeflection.RefinedFlight
