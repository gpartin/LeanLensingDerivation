import LightDeflection.Transport
import LightDeflection.BodyControl
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
noncomputable section
namespace LightDeflection.Mobility
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Matter
open LightDeflection.Joint LightDeflection.Ranging LightDeflection.Receiver
open LightDeflection.Passage
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 2000000

theorem realIn (x : ℝ) : ContDiffAt ℝ 2 (fun u : ℝ => (u:ℂ)) x :=
  Complex.ofRealCLM.contDiff.contDiffAt

theorem takeReal (x : ℂ) : ContDiffAt ℝ 2 Complex.re x :=
  Complex.reCLM.contDiff.contDiffAt

theorem takeImag (x : ℂ) : ContDiffAt ℝ 2 Complex.im x :=
  Complex.imCLM.contDiff.contDiffAt

theorem conjugate (x : ℂ) : ContDiffAt ℝ 2 (fun u : ℂ => starRingEnd ℂ u) x :=
  Complex.conjCLE.contDiff.contDiffAt

attribute [local fun_prop] realIn takeReal takeImag conjugate

/-- Lift the single derivative rules of Variation to the transverse
amplitude and source jointly. Order two allows the two variations to commute. -/
def joint (x : (ℝ × ℝ) → Q) :=
  (∀ i k, ContDiffAt ℝ 2 (fun s : ℝ × ℝ => (x s).chi i k) 0) ∧
  (∀ i k, ContDiffAt ℝ 2 (fun s : ℝ × ℝ => (x s).psi i k) 0)

theorem orbitJoint (n : ℕ) : joint (fun s : ℝ × ℝ => history s.2 n) := by
  have hr (i) : ContDiffAt ℝ 2 (fun s : ℝ × ℝ => rad s.2 i) 0 := by unfold rad radius; fun_prop
  have hp (i) : ContDiffAt ℝ 2 (fun s : ℝ × ℝ => pop s.2 i) 0 := by
    unfold pop population radius w
    fun_prop (disch := norm_num)
  have pos (i) : 0 < pop 0 i := by simpa [pop,population,radius,K] using background_interior.1
  have band (i) : 0 < V2.centeredPhaseRateSq (1/19) (rad 0 i ^2+pop 0 i) := by
    simpa [rad,pop,population,radius,K] using background_interior.2.2.2
  have pitch (i) : ContDiffAt ℝ 2
      (fun s : ℝ × ℝ => Real.sqrt (V2.centeredPhaseRateSq (1/19) (rad s.2 i ^2+pop s.2 i))) 0 := by
    have dh : ContDiffAt ℝ 2
        (fun s : ℝ × ℝ => V2.centeredPhaseRateSq (1/19) (rad s.2 i ^2+pop s.2 i)) 0 := by
      unfold V2.centeredPhaseRateSq
      fun_prop
    exact dh.sqrt (band i).ne'
  constructor
  · intro i k
    change ContDiffAt ℝ 2 (fun s : ℝ × ℝ => V2.clockAmplitude 1 (1/19) K n *
      ((rad s.2 i:ℂ)*haloDirection k)) 0
    fun_prop
  · intro i k
    change ContDiffAt ℝ 2 (fun s : ℝ × ℝ => V2.clockAmplitude (pop s.2 i) (1/19)
      (rad s.2 i ^ 2 + pop s.2 i) n * haloDirection k) 0
    have root := (hp i).sqrt (pos i).ne'
    have unit : ContDiffAt ℝ 2
        (fun s : ℝ × ℝ => V2.harmonicPhaseStep (1/19) (rad s.2 i ^2 + pop s.2 i)) 0 := by
      simp only [V2.harmonicPhaseStep,Complex.mk_eq_add_mul_I]
      fun_prop
    unfold V2.clockAmplitude
    fun_prop

theorem areaJoint {x : (ℝ × ℝ) → Q} (h : joint x) (i : CubicSite) (k : Fin 3) :
    ContDiffAt ℝ 2 (fun s : ℝ × ℝ => W (x s) i k) 0 := by
  obtain ⟨a,b⟩ := h
  fin_cases k <;> simp [W,wedge] <;> fun_prop

theorem adjJoint {x y : (ℝ × ℝ) → C3}
    (a : ∀ k, ContDiffAt ℝ 2 (fun s : ℝ × ℝ => x s k) 0)
    (b : ∀ k, ContDiffAt ℝ 2 (fun s : ℝ × ℝ => y s k) 0) (k : Fin 3) :
    ContDiffAt ℝ 2 (fun s : ℝ × ℝ => adj (x s) (y s) k) 0 := by
  fin_cases k <;> simp [adj] <;> fun_prop

theorem lapJoint {x : (ℝ × ℝ) → CubicSite → C3}
    (a : ∀ i k, ContDiffAt ℝ 2 (fun s : ℝ × ℝ => x s i k) 0) (i : CubicSite) (k : Fin 3) :
    ContDiffAt ℝ 2 (fun s : ℝ × ℝ => lap (x s) i k) 0 := by
  unfold lap scalarC19Laplacian
  fun_prop

theorem densityJoint {x : (ℝ × ℝ) → C3}
    (h : ∀ k, ContDiffAt ℝ 2 (fun s : ℝ × ℝ => x s k) 0) :
    ContDiffAt ℝ 2 (fun s : ℝ × ℝ => density (x s)) 0 := by
  simp only [density,Complex.normSq_apply]
  fun_prop

set_option maxHeartbeats 2400000 in
theorem nextJoint {x y : (ℝ × ℝ) → Q} (h : joint x) (g : joint y) :
    joint (fun s : ℝ × ℝ => advance Wave.tick (x s) (y s)) := by
  have w := lapJoint (x:=fun s : ℝ × ℝ => W (y s)) (areaJoint g)
  have l := lapJoint (x:=fun s : ℝ × ℝ => (y s).chi) g.1
  obtain ⟨ac,ap⟩ := h
  obtain ⟨bc,bp⟩ := g
  constructor <;> intro i k
  all_goals
    have c := densityJoint (x:=fun s : ℝ × ℝ => (y s).chi i) (bc i)
    have p := densityJoint (x:=fun s : ℝ × ℝ => (y s).psi i) (bp i)
  · have z := adjJoint (x:=fun s : ℝ × ℝ => (y s).psi i) (y:=fun s : ℝ × ℝ => lap (W (y s)) i) (bp i) (w i) k
    simp only [advance,advanceRow,kickC,c3Add,c3ScaleReal]
    fun_prop
  · have z := adjJoint (x:=fun s : ℝ × ℝ => (y s).chi i) (y:=fun s : ℝ × ℝ => lap (W (y s)) i) (bc i) (w i) k
    simp only [advance,advanceRow,kickP,c3Add,c3ScaleReal]
    fun_prop


variable {j : CubicSite} (hj : 0 < lateral j) (v : ℝ)

theorem populationJoint (i : CubicSite) :
    ContDiffAt ℝ 2 (fun z : ℝ × ℝ => pop z.2 i) 0 := by
  unfold pop population radius w
  fun_prop (disch := norm_num)

theorem pitchJoint (i : CubicSite) :
    ContDiffAt ℝ 2 (fun z : ℝ × ℝ => pitch i z.2) 0 := by
  apply ContDiffAt.sqrt
  · have u := populationJoint i
    unfold Matter.turn load rad radius
    fun_prop
  · change 1 - Matter.turn i 0 ^ 2 ≠ 0
    rw [turnZero,sinLaw]
    linarith [rangeU.1]

theorem priorJoint (j : CubicSite) (v : ℝ) :
    joint (fun z => runBody j z.1 v z.2 0) := by
  have t : 0 < LeanMetric.alpha.im := LeanMetric.reference_rotors.2.2.2.1
  have z (i) : ContDiffAt ℝ 2 (fun y : ℝ × ℝ => supplement i y.2) 0 := by
    have h := populationJoint i
    have l := pitchJoint i
    apply ContDiffAt.div
    · unfold dose; fun_prop
    · unfold rad radius; fun_prop
    · change rad 0 i * LeanMetric.alpha.im ≠ 0
      have b : 0 < rad 0 i := by norm_num [rad,radius]
      positivity
  have u (i) : ContDiffAt ℝ 2 (fun y : ℝ × ℝ => offsetP i y.2 (driveAt j v i)) 0 := by
    have dp := pitchJoint i
    have py := (orbitJoint 1).2 i 2
    have du := (populationJoint i).sqrt (show pop 0 i ≠ 0 by
      rw [popZero]; exact background_interior.1.ne')
    unfold offsetP
    fun_prop
  change joint (fun z => priorPair (Release.pairSet j) (driveAt j v) z.1 z.2)
  constructor
  · intro i k
    by_cases h : i ∈ Release.pairSet j
    · have dc := (orbitJoint 0).1 i 2
      have dz := z i
      fin_cases k <;> simp [priorPair,h] <;> fun_prop
    · simp only [priorPair,h,ite_false]
      exact (orbitJoint 0).1 i k
  · intro i k
    by_cases h : i ∈ Release.pairSet j
    · have dp := (orbitJoint 0).2 i 2
      have du := u i
      fin_cases k <;> simp [priorPair,h] <;> fun_prop
    · simp only [priorPair,h,ite_false]
      exact (orbitJoint 0).2 i k

theorem propagation (j : CubicSite) (v : ℝ) (k : ℕ) :
    joint (fun z => runBody j z.1 v z.2 k) := by
  induction k using Nat.twoStepInduction with
  | zero => exact priorJoint j v
  | one => exact orbitJoint 1
  | more k u w =>
    exact nextJoint (x:=fun z => runBody j z.1 v z.2 k)
      (y:=fun z => runBody j z.1 v z.2 (k+1)) u w


/-- Swapping amplitude and source derivatives is legitimate on each
finite record. No conclusion about exchange with refinement is used. -/
theorem mixed (f : ℝ × ℝ → ℝ) (h : ContDiffAt ℝ 2 f 0)
    (z : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt (fun a => f (a,s)) 0 0) :
    HasDerivAt (fun a => deriv (fun s => f (a,s)) 0) 0 0 := by
  have x (t : ℝ) := (hasDerivAt_id' t).prodMk (hasDerivAt_const t (0:ℝ))
  have y (t : ℝ) := (hasDerivAt_const t (0:ℝ)).prodMk (hasDerivAt_id' t)
  have d := (h.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have u := (d.hasFDerivAt.comp_hasDerivAt 0 (y 0)).clm_apply
    (hasDerivAt_const (0:ℝ) ((1,0) : ℝ × ℝ))
  have v := (d.hasFDerivAt.comp_hasDerivAt (f:=fun a : ℝ => (a,(0:ℝ))) 0 (x 0)).clm_apply
    (hasDerivAt_const (0:ℝ) ((0,1) : ℝ × ℝ))
  simp only [map_zero,add_zero,Function.comp_def] at u v
  have l : (fun s : ℝ => fderiv ℝ f (0,s) (1,0)) =ᶠ[𝓝 0] (fun _ => 0) := by
    filter_upwards [z,(y 0).continuousAt.eventually (h.eventually (by norm_num))] with s a b
    exact (((b.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt (f:=fun a : ℝ => (a,s)) 0
      ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const 0 s)))).unique a
  have zero := u.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq l)
  rw [h.isSymmSndFDerivAt (by simp) (1,0) (0,1),zero] at v
  apply v.congr_of_eventuallyEq
  filter_upwards [(x 0).continuousAt.eventually (h.eventually (by norm_num))] with a b
  exact ((b.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt (f:=fun s : ℝ => (a,s)) 0
    ((hasDerivAt_const 0 a).prodMk (hasDerivAt_id' (0:ℝ)))).deriv

def value (j : CubicSite) (v : ℝ) (k : ℕ) (z : ℝ × ℝ) :=
  19 * Matter.drift (reach (Release.pairSet j) (k+1)) Release.axis
    (runBody j z.1 v z.2 (k+1)) /
      ((dose (Matter.outward j) z.2 + dose j z.2)/(1/19))

theorem valueJoint (j : CubicSite) (v : ℝ) (k : ℕ) : ContDiffAt ℝ 2 (value j v k) 0 := by
  have w := areaJoint (propagation j v (k+1))
  have u := populationJoint
  have l := pitchJoint
  apply ContDiffAt.div
  · apply ContDiffAt.mul contDiffAt_const
    unfold Matter.drift
    apply ContDiffAt.sum
    intro i _
    apply ContDiffAt.sum
    intro d _
    simp only [flowArea,Complex.star_def,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    fun_prop
  · unfold dose; fun_prop
  · simp only [Prod.snd_zero,dose,pitchZero,popZero]
    have := positiveS
    have := background_interior.1
    positivity

theorem noArea (j : CubicSite) (v s : ℝ) (k : ℕ) (i : CubicSite) :
    W (runBody j 0 v s k) i = 0 := by
  apply axialArea
  refine axialForever (x:=priorPair (Release.pairSet j) (driveAt j v) 0 s)
    (y:=history s 1) ?_ (gravityAxial s 1) k i
  intro m
  by_cases h : m ∈ Release.pairSet j
  · simp [Dynamic.axial,priorPair,h]
  · simpa only [priorPair,h,ite_false,Dynamic.axial] using gravityAxial s 0 m

theorem noCurrent (j : CubicSite) (v s : ℝ) (k : ℕ) : value j v k (0,s) = 0 := by
  simp [value,Matter.drift,flowArea,noArea]

theorem transverse (j : CubicSite) (v s : ℝ) (k : ℕ) :
    regular (fun a => runBody j a v s k) := by
  induction k using Nat.twoStepInduction with
  | zero =>
    change regular (fun a => priorPair (Release.pairSet j) (driveAt j v) a s)
    constructor <;> intro i m <;> by_cases h : i ∈ Release.pairSet j <;>
      fin_cases m <;> simp [priorPair,h]; fun_prop
  | one =>
    change regular (fun _ => history s 1)
    constructor <;> intro i m <;> exact differentiableAt_const _
  | more k u w =>
    exact nextSmooth (x:=fun a => runBody j a v s k) (y:=fun a => runBody j a v s (k+1)) u w

theorem sumZero {ι : Type} {f : ι → ℝ → ℝ} {D : Finset ι}
    (h : ∀ i ∈ D, HasDerivAt (f i) 0 0) :
    HasDerivAt (fun a => ∑ i ∈ D, f i a) 0 0 := by
  simpa using HasDerivAt.fun_sum (A':=fun _ => 0) h

theorem noLinear (j : CubicSite) (v s : ℝ) (k : ℕ) :
    HasDerivAt (fun a => value j v k (a,s)) 0 0 := by
  have w := areaSmooth (transverse j v s (k+1))
  have prod (i l : CubicSite) (u : Fin 3) :
      HasDerivAt (fun a => (star (W (runBody j a v s (k+1)) i u) *
        W (runBody j a v s (k+1)) l u).im) 0 0 := by
    have d := ((w i u).hasDerivAt.star.mul (w l u).hasDerivAt)
    have y := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 d
    simpa [Function.comp_def,noArea] using y
  have scale {f : ℝ → ℝ} (b : ℝ) (h : HasDerivAt f 0 0) :
      HasDerivAt (fun a => b * f a) 0 0 := by simpa using h.const_mul b
  have divide {f : ℝ → ℝ} (b : ℝ) (h : HasDerivAt f 0 0) :
      HasDerivAt (fun a => f a / b) 0 0 := by simpa using h.div_const b
  simp only [value,Matter.drift,flowArea]
  apply divide
  apply scale
  apply sumZero
  intro i _
  apply sumZero
  intro d _
  apply scale
  apply scale
  apply sumZero
  intro u _
  exact prod _ _ _

theorem matched (a : ℝ) (m N : ℕ) (hn : 0 < N) (k : ℕ) :
    Passage.current (record hj a v m N hn) k =ᶠ[𝓝 0]
      fun s => value j v k (a,s) := by
  filter_upwards [chargePair (radialLink j).1 (driveAt j v) a] with s c
  simp only [Passage.current,record,totalCharge,Release.pairSet,runBody,c,value]

theorem trackEq (a : ℝ) (k : ℕ) :
    track hj a v k = deriv (fun s => value j v k (a,s)) 0 :=
  (matched hj v a 0 1 (by decide) k).deriv_eq

theorem trackZero (k : ℕ) : track hj 0 v k = 0 := by
  simp [trackEq,noCurrent]

theorem trackFlat (k : ℕ) : HasDerivAt (fun a => track hj a v k) 0 0 := by
  simp only [trackEq]
  exact mixed _ (valueJoint j v k) (Eventually.of_forall fun s => noLinear j v s k)

variable (m N : ℕ) (hn : 0 < N)

theorem rateZero : bodyRate (record hj 0 v m N hn) = 0 := by
  rw [Passage.window,trackZero,trackZero,sub_zero,zero_div]

theorem rateFlat : HasDerivAt (fun a => bodyRate (record hj a v m N hn)) 0 0 := by
  simp only [Passage.window]
  simpa using! ((trackFlat hj v (m+N)).fun_sub (trackFlat hj v m)).div_const (N:ℝ)

theorem rangeStep (a : ℝ) :
    Ranging.baseline (record hj a v (m+1) N hn) =
      Ranging.baseline (record hj a v m N hn) - (1/19)^2 * value j v m (a,0) := by
  let p := record hj a v m N hn
  have t := (matched hj v a m N hn m).self_of_nhds
  have b := bodyVelocity p.valid.self_of_nhds.1 (n:=m) (Finset.Subset.refl _) p.chart
  change Passage.current p m 0 = value j v m (a,0) at t
  rw [← t]
  change -Matter.center p.chart p.patch (p.body 0) (history 0) (m+1) =
    -Matter.center p.chart p.patch (p.body 0) (history 0) m - (1/19)^2 * Passage.current p m 0
  rw [Passage.current,totalCharge]
  linear_combination -b

theorem rangeZero :
    Ranging.baseline (record hj 0 v m N hn) = (lateral j:ℝ) + 1 := by
  induction m with
  | zero => exact PushBalance.radius hj 0 v N hn
  | succ m h => rw [rangeStep,h,noCurrent,mul_zero,sub_zero]

theorem rangeFlat :
    HasDerivAt (fun a => Ranging.baseline (record hj a v m N hn)) 0 0 := by
  induction m with
  | zero => simp only [PushBalance.radius]; exact hasDerivAt_const _ _
  | succ m h =>
    simp only [rangeStep]
    simpa only [mul_zero,sub_zero] using! h.fun_sub ((noLinear j v 0 m).const_mul ((1/19:ℝ)^2))

/-- The actual measured radius varies with the preparation. Keep it in
the response, including when the start is well after the first kick. -/
def calibrated (n : ℕ) (a : ℝ) :=
  Release.conversion n * (massFactor n (Ranging.baseline (record hj a v m N hn)) *
    bodyRate (record hj a v m N hn))

theorem flatCalibration (n : ℕ) :
    HasDerivAt (calibrated hj v m N hn n) 0 0 := by
  have r := rangeFlat hj v m N hn
  have b := rateFlat hj v m N hn
  have d := (((r.const_mul (unitLength n)).pow 2).mul_const (unitLength n / unitTime n ^ 2))
  simpa only [mul_zero,zero_mul,add_zero,calibrated,massFactor] using!
    (d.fun_mul b).const_mul (Release.conversion n)

theorem smallMoving (n : ℕ) (hv : 0 < v) {ε : ℝ} (he : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ a < ε ∧
      0 < speedAfter (Matter.outward j) j inwardChart a v 0 ∧
      0 < Ranging.baseline (record hj a v m N hn) ∧
      |Ranging.baseline (record hj a v m N hn) - ((lateral j:ℝ)+1)| < ε ∧
      |calibrated hj v m N hn n a| < ε := by
  have u := (rangeFlat hj v m N hn).continuousAt.tendsto
  have d := (flatCalibration hj v m N hn n).continuousAt.tendsto
  simp only [rangeZero] at u
  simp only [calibrated,rateZero,mul_zero] at d
  have pos : 0 < (lateral j:ℝ)+1 := by
    have q : 0 < (lateral j:ℝ) := by exact_mod_cast hj
    positivity
  have f : ∀ᶠ a in 𝓝[>] (0:ℝ), a < ε ∧
      0 < Ranging.baseline (record hj a v m N hn) ∧
      |Ranging.baseline (record hj a v m N hn) - ((lateral j:ℝ)+1)| < ε ∧
      |calibrated hj v m N hn n a| < ε := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [gt_mem_nhds he,u.eventually (lt_mem_nhds pos),
      Metric.tendsto_nhds.mp u ε he,Metric.tendsto_nhds.mp d ε he] with a l h b c
    exact ⟨l,h,by simpa [Real.dist_eq] using b,by simpa [Real.dist_eq,calibrated] using c⟩
  obtain ⟨a,ha,b,c,d'⟩ := ((show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from self_mem_nhdsWithin).and f).exists
  obtain ⟨l,r,_⟩ := nearer hj
  refine ⟨a,ha,b,?_,c,d'⟩
  rw [freeSpeed (radialLink j).1 l r (radialLink j).2]
  exact mul_pos (mobile (ne_of_gt ha)) hv

/-- Retain the exact optical history and cuts, and recompute the ruler
for the matter probe. The amplitude is chosen *after* the finite window.
This does not give a fixed-preparation counterexample. -/
theorem matchedSmall {n : ℕ} {p : Sample} (h : Aligned p n) (hv : 0 < v)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (a : ℝ) (q : Sample), 0 < a ∧ a < ε ∧ q.p = record hj a v m N hn ∧
      0 < speedAfter (Matter.outward j) j inwardChart a v 0 ∧
      0 < totalCharge q.p 0 ∧ totalCharge q.p 0 = totalCharge (record hj 1 v m N hn) 0 ∧
      Aligned q n ∧ q.x = p.x ∧ (∀ ω, optical q ω = optical p ω) ∧
      |Ranging.baseline q.p - ((lateral j:ℝ)+1)| < ε ∧
      |Release.conversion n * material q| < ε := by
  obtain ⟨a,ha,b,vel,r,near,small⟩ := smallMoving hj v m N hn n hv he
  obtain ⟨_,d,f⟩ := recordData hj a v m N hn
  let t := {p with p := record hj a v m N hn, smoothChange := f, smoothAmount := d}
  obtain ⟨q,g,x,y,o⟩ := alignSample t n h.refined h.timePos rfl r
  have eq (u : ℝ) : totalCharge (record hj u v m N hn) 0 =
      (dose (Matter.outward j) 0 + dose j 0) / (1/19) :=
    (chargePair (radialLink j).1 (driveAt j v) u).self_of_nhds
  change q.p = record hj a v m N hn at y
  refine ⟨a,q,ha,b,y,vel,?_,?_,g,x,?_,y.symm ▸ near,?_⟩
  · rw [y,eq]
    obtain ⟨l,r',_⟩ := nearer hj
    have := (positiveDose l).self_of_nhds
    have := (positiveDose r').self_of_nhds
    positivity
  · rw [y,eq,eq]
  · intro ω
    rw [o,Joint.optical,h.impact]
  · rw [material,g.scale,y]
    exact small

/-- A preparation-uniform claim is impossible even if later currents
conspire to cancel the initial kick. Keep a symbolic candidate c. -/
theorem alternatives {n : ℕ} {p : Sample} (h : Aligned p n) (hv : 0 < v)
    {ε : ℝ} (he : 0 < ε) (ω c : ℝ) :
    ∃ (a : ℝ) (q : Sample), 0 < a ∧ a < ε ∧ q.p = record hj a v m N hn ∧
      0 < speedAfter (Matter.outward j) j inwardChart a v 0 ∧
      0 < totalCharge q.p 0 ∧ Aligned q n ∧ q.x = p.x ∧ optical q ω = optical p ω ∧
      |Release.conversion n * material q| < ε ∧
      |Release.conversion n * optical p ω| - |c| * ε ≤
        |Release.conversion n * (optical q ω - c * material q)| := by
  obtain ⟨a,q,u,w,b,d,f,_,z,r,l,_,t⟩ := matchedSmall hj v m N hn h hv he
  refine ⟨a,q,u,w,b,d,f,z,r,l ω,t,?_⟩
  rw [l,mul_sub,mul_left_comm (Release.conversion n) c]
  have v' := abs_sub_abs_le_abs_sub (Release.conversion n * optical p ω)
    (c * (Release.conversion n * material q))
  rw [abs_mul c] at v'
  exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left t.le (abs_nonneg c)) _) v'

/-- Quantifier check. Even with every observation window and optical
record specified first, a *varying* mobile preparation can lose the entire
calibration. This is deliberately weaker than a fixed-preparation result. -/
theorem varying (p : ℕ → Sample) (mesh m N : ℕ → ℕ)
    (valid : ∀ i, Aligned (p i) (mesh i)) (duration : ∀ i, 0 < N i)
    (site : ℕ → CubicSite) (side : ∀ i, 0 < lateral (site i))
    (push : ℕ → ℝ) (positive : ∀ i, 0 < push i)
    (ε : ℕ → ℝ) (pos : ∀ i, 0 < ε i) (small : Tendsto ε atTop (𝓝 0)) :
    ∃ (a : ℕ → ℝ) (q : ℕ → Sample),
      (∀ i, 0 < a i ∧ a i < ε i ∧
        (q i).p = record (side i) (a i) (push i) (m i) (N i) (duration i) ∧
        0 < speedAfter (Matter.outward (site i)) (site i) inwardChart (a i) (push i) 0 ∧
        0 < totalCharge (q i).p 0 ∧ Aligned (q i) (mesh i) ∧
        (q i).x = (p i).x ∧ (∀ ω, optical (q i) ω = optical (p i) ω) ∧
        |Ranging.baseline (q i).p - ((lateral (site i):ℝ)+1)| < ε i) ∧
      Tendsto a atTop (𝓝 0) ∧
      Tendsto (fun i => Release.conversion (mesh i) * material (q i)) atTop (𝓝 0) := by
  choose a q h using fun i => matchedSmall (side i) (push i) (m i) (N i) (duration i)
    (valid i) (positive i) (pos i)
  refine ⟨a,q,?_,?_,?_⟩
  · intro i
    obtain ⟨u,b,c,d,e,_,g,x,y,z,_⟩ := h i
    exact ⟨u,b,c,d,e,g,x,y,z⟩
  · exact squeeze_zero (fun i => (h i).1.le) (fun i => (h i).2.1.le) small
  · apply squeeze_zero_norm' _ small
    filter_upwards with i
    obtain ⟨_,_,_,_,_,_,_,_,_,_,t⟩ := h i
    simpa only [Real.norm_eq_abs] using t.le

theorem residualLimit (q : ℕ → Sample) (mesh : ℕ → ℕ) (ω : ℕ → ℝ)
    (zero : Tendsto (fun i => Release.conversion (mesh i) * material (q i)) atTop (𝓝 0))
    {L : ℝ} (light : Tendsto (fun i => Release.conversion (mesh i) * optical (q i) (ω i))
      atTop (𝓝 L)) (c : ℝ) :
    Tendsto (fun i => Release.conversion (mesh i) *
      (optical (q i) (ω i) - c * material (q i))) atTop (𝓝 L) := by
  have h := light.sub (zero.const_mul c)
  rw [mul_zero,sub_zero] at h
  apply h.congr'
  filter_upwards with i
  ring

end LightDeflection.Mobility
