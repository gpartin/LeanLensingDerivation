import LightDeflection.JointChannels
import LightDeflection.PushGravity
import LightDeflection.MassCompare
noncomputable section
namespace LightDeflection.Release
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Matter
open LightDeflection.Joint LightDeflection.Ranging LightDeflection.Receiver
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1500000


/-- Unpushed Stage 15D pair as an actual one-update control. This is
a diagnostic for the finite identities, not a post-transient body. -/
def axis : Shape := fun i => -(lateral i : ℝ)
def pairSet (j : CubicSite) : Patch := {Matter.outward j,j}
def trial (j : CubicSite) (a s : ℝ) :=
  launchPair (pairSet j) (driveAt j 0) a s

variable {j : CubicSite}

def probe (hj : 0 < lateral j) (a : ℝ) : Probe where
  body := trial j a
  patch := pairSet j
  chart := axis
  start := 0
  count := 1
  duration := by decide
  valid := by
    obtain ⟨l,r,_⟩ := nearer hj
    filter_upwards [environment,chargePair (radialLink j).1 (driveAt j 0) a,
      positiveDose l,positiveDose r] with s e q u v
    exact ⟨pairDressed _ _ _ e.1,q.symm ▸ show (dose (Matter.outward j) s + dose j s)/(1/19) ≠ 0 by
      positivity⟩

theorem amountLaw (hj : 0 < lateral j) (a : ℝ) :
    totalCharge (probe hj a) =ᶠ[𝓝 0]
      (fun s => (dose (Matter.outward j) s + dose j s)/(1/19)) :=
  chargePair (radialLink j).1 (driveAt j 0) a

theorem amountSmooth (hj : 0 < lateral j) (a : ℝ) :
    DifferentiableAt ℝ (totalCharge (probe hj a)) 0 := by
  obtain ⟨l,r,_⟩ := nearer hj
  exact (((loadContinuous _ l).2.add (loadContinuous _ r).2).div_const (1/19)).congr_of_eventuallyEq
    (amountLaw hj a)

theorem centerScale (A : Patch) (q r : History) (n : ℕ) :
    Matter.center axis A q r n = 2 * Matter.center inwardChart A q r n := by
  unfold Matter.center Matter.moment
  rw [← mul_div_assoc,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold axis inwardChart
  ring

theorem meanLaw (hj : 0 < lateral j) (a s : ℝ) :
    bodyMean (probe hj a) s = 2 * acceleration (Matter.outward j) j inwardChart a 0 s := by
  simp only [bodyMean,probe,trial,pairSet,Finset.sum_range_one,Nat.cast_one,div_one,
    acceleration,path,accel,centerScale]
  ring

def response (j : CubicSite) (a : ℝ) :=
  2 * fallScale a * (dclock j - dclock (Matter.outward j))

theorem releaseSlope (hj : 0 < lateral j) (a : ℝ) :
    HasDerivAt (bodyMean (probe hj a)) (response j a) 0 := by
  obtain ⟨l,r,_⟩ := nearer hj
  rw [funext (meanLaw hj a),response,mul_assoc]
  exact (Matter.sourceSlope (radialLink j).1 l r (radialLink j).2 a).const_mul 2

theorem responsePos (hj : 0 < lateral j) {a : ℝ} (ha : a ≠ 0) :
    0 < response j a := by
  have gpos : 0 < Matter.g := by norm_num [Matter.g,Stage2.slope,w]
  have d := (nearer hj).2.2
  unfold response fallScale Matter.H
  positivity

theorem changeSmooth (hj : 0 < lateral j) (a : ℝ) :
    DifferentiableAt ℝ (change (probe hj a)) 0 :=
  (amountSmooth hj a).mul ((releaseSlope hj a).differentiableAt.congr_of_eventuallyEq
    (matchMean _).symm)

theorem rateLaw (hj : 0 < lateral j) (a : ℝ) :
    bodyRate (probe hj a) = response j a :=
  (bodySlope _ (changeSmooth hj a) (amountSmooth hj a)).unique (releaseSlope hj a)

/-- The radius follows from the two equal source-free charge weights. -/
theorem radiusLaw (hj : 0 < lateral j) (a : ℝ) :
    Ranging.baseline (probe hj a) = (lateral j:ℝ)+1 := by
  let i := Matter.outward j
  have e : lateral i = lateral j + 2 := by
    simp [i,lateral,Matter.outward,mirror]
    ring
  have c (k : CubicSite) (m : k ∈ pairSet j) :
      excess (trial j a 0) (history 0) 0 k = bath * S / (1/19) := by
    rw [trial,(matterStart (pairSet j) (driveAt j 0) a k).self_of_nhds,
        ite_eq_left m,dose,popZero,pitchZero]
  have t := (amountLaw hj a).self_of_nhds
  change amount (pairSet j) (trial j a 0) (history 0) =
    (dose i 0 + dose j 0)/(1/19) at t
  change -Matter.center axis (pairSet j) (trial j a 0) (history 0) 0 = _
  rw [Matter.center,t,dose,dose,popZero,popZero,pitchZero,pitchZero,Matter.moment,reach]
  have p : pairSet j = {i,j} := rfl
  rw [p,Finset.sum_pair (show i ≠ j from (radialLink j).1.ne),
    c i (by rw [p]; simp), c j (by rw [p]; simp)]
  have hb := background_interior.1
  have hs := positiveS
  rw [axis,axis,e]
  push_cast
  field_simp
  ring

/-- Fresh releases along one diagonal. k indexes position, never time. -/
def radial (k : ℕ) : CubicSite := ![0, (k:ℤ), -(k:ℤ)]

theorem outwardRadial (k : ℕ) : Matter.outward (radial k) = radial (k+1) := by
  funext i
  fin_cases i <;> simp [radial,Matter.outward,lateral,mirror] <;> ring

theorem radialSize (k : ℕ) : latticeRadius (radial k) = (k:ℝ)*Real.sqrt 2 := by
  unfold latticeRadius
  rw [PiLp.norm_eq_of_L2,Fin.sum_univ_three]
  simp [radial]
  rw [show (k:ℝ)^2+(k:ℝ)^2=(k:ℝ)^2*2 by ring,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (Nat.cast_nonneg _)]

theorem radialFar : Tendsto (fun k : ℕ => (k:ℝ)*dclock (radial k))
    atTop (𝓝 (mu / Real.sqrt 2)) := by
  have inj : Function.Injective radial := by
    intro i j h
    have e := congrFun h 1
    simpa [radial] using e
  have t := (farCalibration 1).comp inj.tendsto_cofinite
  simp only [Nat.cofinite_eq_atTop,Function.comp_def,radialSize,Matter.potential,one_mul] at t
  apply (t.div_const (Real.sqrt 2)).congr
  intro k
  have h : Real.sqrt 2 ≠ 0 := by positivity
  field_simp

def band (a : ℝ) (n : ℕ) := (n:ℝ) * ∑ k ∈ Finset.range n, response (radial (n+k)) a

theorem bandLaw (a : ℝ) (n : ℕ) :
    band a n = n * (2 * fallScale a * (dclock (radial n) - dclock (radial (n+n)))) := by
  have t := Finset.sum_range_sub (fun k => dclock (radial (n+k))) n
  simp only [Nat.add_zero,← Nat.add_assoc] at t
  rw [Finset.sum_sub_distrib] at t
  simp only [band,response,outwardRadial,← Finset.mul_sum,Finset.sum_sub_distrib]
  rw [← neg_sub (dclock (radial (n+n))) (dclock (radial n)),← t]
  ring

/-- An averaged inverse-square law for the one-step response.
No pointwise differentiation of an asymptotic expansion. -/
theorem bandLimit (a : ℝ) : Tendsto (band a) atTop (𝓝 (fallScale a * (mu / Real.sqrt 2))) := by
  have double := radialFar.comp (show Tendsto (fun n : ℕ => n+n) atTop atTop from
    tendsto_atTop_mono (fun n => Nat.le_add_right n n) tendsto_id)
  rw [show fallScale a * (mu / Real.sqrt 2) =
    2 * fallScale a * (mu / Real.sqrt 2 - mu / Real.sqrt 2 / 2) by ring]
  apply ((radialFar.sub (double.div_const 2)).const_mul (2 * fallScale a)).congr
  intro n
  simp only [Function.comp_def,bandLaw,Nat.cast_add]
  ring

theorem bandPositive {a : ℝ} (ha : a ≠ 0) : 0 < fallScale a * (mu / Real.sqrt 2) := by
  have gpos : 0 < Matter.g := by norm_num [Matter.g,Stage2.slope,w]
  have p := mu_pos
  unfold fallScale Matter.H
  positivity

/-- Mass inferred from the release derivative only, with external unit conversion γ.
The optical angle never enters this definition. -/
def initialMass (j : CubicSite) (a : ℝ) (n : ℕ) (γ : ℝ) :=
  γ * (massFactor n ((lateral j:ℝ)+1) * response j a)

variable (l : Sample) (hj : 0 < lateral j) (a : ℝ) {n : ℕ}
  (hn : 0 < n) (ht : 0 < legTime 76 n)

theorem alignedTrial (hn : 0 < n) (ht : 0 < legTime 76 n) :
    ∃ p : Sample, Aligned p n ∧ p.p = probe hj a ∧
    (∀ ω, optical p ω = unitLength n * l.x.b * lightRate l.x ω l.incoming l.outgoing) := by
  let q := {l with p := probe hj a, smoothChange := changeSmooth hj a,
                   smoothAmount := amountSmooth hj a}
  have y : 0 < (lateral j:ℝ) := by exact_mod_cast hj
  have b : 0 < Ranging.baseline q.p := by
    change 0 < Ranging.baseline (probe hj a)
    rw [radiusLaw]
    positivity
  obtain ⟨p,h,_,r,o⟩ := alignSample q n hn ht rfl b
  exact ⟨p,h,r,o⟩

theorem massLaw (p : Sample) (h : Aligned p n) (e : p.p = probe hj a) (γ : ℝ) :
    γ * material p = initialMass j a n γ := by
  rw [material,h.scale,e,rateLaw,radiusLaw]
  rfl

theorem massPositive (p : Sample) (h : Aligned p n) (e : p.p = probe hj a)
    (ha : a ≠ 0) {γ : ℝ} (hg : 0 < γ) : 0 < initialMass j a n γ := by
  rw [← massLaw hj a p h e,material,e,rateLaw]
  exact mul_pos hg (mul_pos p.scalePos (responsePos hj ha))

theorem twiceAmplitude (γ : ℝ) :
    initialMass j (2*a) n γ = 4 * initialMass j a n γ := by
  unfold initialMass response fallScale
  ring

/-- The same calibrated optical record cannot cancel both material preparations.
All stock, work and seven directional terms are retained in combinedSlope. -/
theorem separate (p q : Sample) (hp : Aligned p n) (hq : Aligned q n)
    (e : p.p = probe hj a) (f : q.p = probe hj (2*a)) (ω c γ : ℝ)
    (same : optical p ω = optical q ω) :
    Tendsto (fun s => combinedSlope p n c γ s - combinedSlope q n c γ s)
      (𝓝[≠] 0) (𝓝 (3*c*initialMass j a n γ)) := by
  have t := (nativeCombined p n hp c γ ω).sub (nativeCombined q n hq c γ ω)
  rw [same,mul_sub,mul_sub γ (optical q ω) (c * material q),
    mul_left_comm γ c (material p),mul_left_comm γ c (material q),
    massLaw hj a p hp e,massLaw hj (2*a) q hq f,twiceAmplitude] at t
  convert t using 2
  ring

theorem obstruction (l : Sample) (hn : 0 < n) (ht : 0 < legTime 76 n)
    (ha : a ≠ 0) (ω : ℝ) {γ : ℝ} (hg : 0 < γ) :
    ∃ p q : Sample, Aligned p n ∧ Aligned q n ∧
      p.p = probe hj a ∧ q.p = probe hj (2*a) ∧
      (totalCharge p.p =ᶠ[𝓝 0] totalCharge q.p) ∧
      (∀ w, optical p w = optical q w) ∧
      0 < initialMass j a n γ ∧
      ∀ E F : ℝ, (∀ᶠ s in 𝓝[≠] (0:ℝ), |combinedSlope p n 4 γ s| ≤ E) →
        (∀ᶠ s in 𝓝[≠] (0:ℝ), |combinedSlope q n 4 γ s| ≤ F) →
        12 * initialMass j a n γ ≤ E + F := by
  obtain ⟨p,hp,e,u⟩ := alignedTrial l hj a hn ht
  obtain ⟨q,hq,f,v⟩ := alignedTrial l hj (2*a) hn ht
  have same := fun w => (u w).trans (v w).symm
  refine ⟨p,q,hp,hq,e,f,?_,same,massPositive hj a p hp e ha hg,?_⟩
  · rw [e,f]
    exact (amountLaw hj a).trans (amountLaw hj (2*a)).symm
  intro E F r t
  have h := separate hj a p q hp hq e f ω 4 γ (same ω)
  rw [show (12:ℝ) = 3*4 by norm_num]
  apply le_of_tendsto h
  filter_upwards [r,t] with s x y
  linarith only [le_abs_self _ |>.trans x,neg_le_abs _ |>.trans y]

open LightDeflection.EntranceTiming

/-- Both endpoints carry the same leading 1/r tail. -/
theorem adjacentFade :
    Tendsto (fun k : ℕ => (k:ℝ) * response (radial k) a) atTop (𝓝 0) := by
  have shifted := radialFar.comp (tendsto_add_atTop_nat 1)
  have small : Tendsto (fun k : ℕ => dclock (radial (k+1))) atTop (𝓝 0) := by
    have z := shifted.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    apply z.congr
    intro k
    simp only [Function.comp_def]
    exact mul_div_cancel_left₀ _ (by positivity)
  have t := ((radialFar.sub shifted).add small).const_mul (2 * fallScale a)
  rw [sub_self,zero_add,mul_zero] at t
  apply t.congr
  intro k
  simp only [Function.comp_def,response,outwardRadial,Nat.cast_add,Nat.cast_one]
  ring

/-- At fixed measured radius, any material reading uses the same factor
on n times its native acceleration. -/
theorem factorLaw (hn : 0 < n) (r u γ : ℝ) :
    γ * (massFactor n r * u) =
    γ * ((unitLength n * r)^2 * (legTime 76 n / (2*rate^2))) * ((n:ℝ) * u) := by
  have h : (n:ℝ) ≠ 0 := by positivity
  have w := ratePos.ne'
  unfold massFactor unitLength unitTime pitchStep PulseSpeed.mesh
  field_simp

theorem radiusLimit {T : ℝ} (time : Tendsto (fun k => legTime 76 k) atTop (𝓝 T)) :
    Tendsto (fun k => unitLength k * ((lateral (radial k):ℝ)+1)) atTop (𝓝 T) := by
  have u : Tendsto pitchStep atTop (𝓝 0) := PulseSpeed.meshSmall.mono_right nhdsWithin_le_nhds
  have t := time.mul (((u.const_add 2).div_const 2))
  norm_num at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  have h : (k:ℝ) ≠ 0 := by positivity
  simp [unitLength,pitchStep,PulseSpeed.mesh,lateral,radial]
  field_simp
  ring

/-- A fixed-amplitude release gives zero in physical units at a finite
limiting conversion and lag, even at nonzero measured radius. -/
theorem releaseFades {T G : ℝ} {γ : ℕ → ℝ}
    (time : Tendsto (fun k => legTime 76 k) atTop (𝓝 T))
    (source : Tendsto γ atTop (𝓝 G)) :
    Tendsto (fun k => initialMass (radial k) a k (γ k)) atTop (𝓝 0) := by
  have t := (source.mul (((radiusLimit time).pow 2).mul
    (time.div_const (2*rate^2)))).mul (adjacentFade a)
  rw [mul_zero] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact (factorLaw hk _ _ _).symm

/-- Integrate the measured release acceleration over radial cells of width
2d from 2dN to 4dN. Divide by 1/(2dN) - 1/(4dN), i.e. multiply by 4dN.
γ converts the source, independently of either angular reading. -/
def integratedMass (a : ℝ) (n N : ℕ) (γ : ℝ) :=
  let d := unitLength n
  (4*d*N) * ∑ k ∈ Finset.range N, (2*d) *
    (γ * (d / unitTime n ^ 2) * response (radial (N+k)) a)

theorem integralLaw (hn : 0 < n) (N : ℕ) (γ : ℝ) :
    integratedMass a n N γ =
    (γ * (Real.sqrt 2 * unitLength n)) * (legTime 76 n / rate)^2 *
      Real.sqrt 2 * band a N := by
  have h := timeRatio n hn
  have u := congrArg (fun x : ℝ => x^2) h
  simp only [div_pow,mul_pow] at u
  have t : (legTime 76 n / rate)^2 = 4 * (unitLength n ^ 2 / unitTime n ^ 2) := by
    rw [u,div_pow]
    ring
  simp only [integratedMass,← Finset.mul_sum,band,t]
  have sq : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  generalize Real.sqrt 2 = x at *
  ring_nf
  rw [sq]
  ring

/-- The existing point-source convention s = σ / mesh, using the
measured length per Euclidean lattice unit along this diagonal. -/
def conversion (n : ℕ) := 1 / (Real.sqrt 2 * unitLength n)

def scale (a T : ℝ) := fallScale a * mu * (T/rate)^2

theorem scalePositive (ha : a ≠ 0) {T : ℝ} (ht : 0 < T) : 0 < scale a T := by
  have gpos : 0 < Matter.g := by norm_num [Matter.g,Stage2.slope,w]
  have p := mu_pos
  have r := ratePos
  unfold scale fallScale Matter.H
  positivity

theorem scaleLimit {T : ℝ} (ht : 0 < T)
    (time : Tendsto (fun k => legTime 76 k) atTop (𝓝 T))
    {N : ℕ → ℕ} (far : Tendsto N atTop atTop) :
    Tendsto (fun k => integratedMass a k (N k) (conversion k)) atTop (𝓝 (scale a T)) := by
  have h := ((time.div_const rate).pow 2).mul
    (((bandLimit a).comp far).const_mul (Real.sqrt 2))
  have b : Real.sqrt 2 ≠ 0 := by positivity
  rw [show (T / rate)^2 * (Real.sqrt 2 * (fallScale a * (mu / Real.sqrt 2))) =
    scale a T by unfold scale; field_simp] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0,time.eventually (lt_mem_nhds ht)] with k hk y
  have v : 0 < unitLength k := rangePositive hk y
  rw [integralLaw a hk,conversion,one_div,inv_mul_cancel₀ (by positivity),one_mul]
  simp only [Function.comp_def,mul_assoc]

theorem scaleTwice (T : ℝ) : scale (2*a) T = 4 * scale a T := by
  unfold scale fallScale
  ring

/-- The movement signal divided by the independently measured push
response loses its amplitude dependence. This is a different observable. -/
theorem pushNormalized (ha : a ≠ 0) (T : ℝ) :
    inverseResponse a * scale a T =
      19*Matter.H*Matter.g/S * mu * (T/rate)^2 := by
  rw [scale,← mul_assoc,← mul_assoc,normalizedResponse ha]

/-- On the first moving layer, only links between the prepared sites can
contribute. Reuse the off-pair field support and the unique C19 step. -/
theorem onlyDiagonal {s : ℝ} (b : Bath (history s)) (d : C19Neighbor)
    (x : d ≠ 15) (y : d ≠ 16) :
    bodyChannels (probe hj a) s d = 0 := by
  have h := (radialLink j).1
  have t : nb j 16 = Matter.outward j := by
    calc
      _ = nb (nb (Matter.outward j) 15) (c19Reverse 15) := by rw [h.near]; rfl
      _ = _ := reverseSite _ _
  have off := noOuter (pairSet j) (driveAt j 0) a b
  have z (i : CubicSite) : Matter.flow (trial j a s 2) i (nb i d) = 0 := by
    by_cases m : i ∈ pairSet j
    · by_cases v : nb i d ∈ pairSet j
      · have u : nb i d = i := by
          simp only [pairSet,Finset.mem_insert,Finset.mem_singleton] at m v
          rcases m with rfl | rfl
          · exact v.resolve_right (fun e => x (uniqueStep _ (e.trans h.near.symm)))
          · exact v.resolve_left (fun e => y (uniqueStep _ (e.trans t.symm)))
        rw [u]
        have r := flowRev (trial j a s 2) i i
        linarith
      rw [flowArea,trial,off _ v]
      simp
    rw [flowArea,trial,off _ m]
    simp
  have r (i : CubicSite) : Matter.flow (trial j a s 1) i (nb i d) = 0 := by
    change Matter.flow (history s 1) i (nb i d) = 0
    rw [flowArea,axialArea (b.axis 1 i)]
    simp
  simp only [bodyChannels,areaRow,probe,Nat.zero_add,z,r,mul_zero,Finset.sum_const_zero,sub_zero]

theorem sixVanish :
    ∀ᶠ s in 𝓝 (0:ℝ), seven (correctedBody (probe hj a) s) =
     2 * (correctedBody (probe hj a) s 15 - correctedBody (probe hj a) s 16) := by
  filter_upwards [environment] with s b
  have hz (d : C19Neighbor) (x : d ≠ 15) (y : d ≠ 16) :
      correctedBody (probe hj a) s d = 0 := by
    rw [correctedBody,onlyDiagonal hj a b.1 d x y,
      onlyDiagonal hj a environment.self_of_nhds.1 d x y,mul_zero,sub_zero,mul_zero]
  simp (disch := decide) only [seven,hz,sub_self,zero_add]

theorem diagonalSlope (p : Sample) (e : p.p = probe hj a) :
    HasDerivAt (fun s => 2 * (correctedBody p.p s 15 - correctedBody p.p s 16))
      (response j a) 0 := by
  have h := bodyReadSlope p
  rw [e,rateLaw] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [correctedExact p (by rw [e]; rfl),sixVanish hj a] with s b t
  rw [b,sevenExact,e,t]

/-- Link the annular estimator to precisely the radii used in the joint
comparison. Each sample is weighted by the cell width over its squared
midpoint radius and the inverse-radius difference of the annulus. -/
theorem weighted (n N : ℕ) (γ : ℝ) :
    integratedMass a n N γ = ∑ k ∈ Finset.range N,
      (8 * (N:ℝ) / (2*((N+k : ℕ):ℝ)+1)^2) *
        initialMass (radial (N+k)) a n γ := by
  simp only [integratedMass,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have h : (2*((N+k : ℕ):ℝ)+1) ≠ 0 := by positivity
  have r : (lateral (radial (N+k)):ℝ)+1 = 2*((N+k : ℕ):ℝ)+1 := by
    simp [lateral,radial]
    ring
  rw [initialMass,r,massFactor]
  rw [div_mul_eq_mul_div,eq_div_iff (pow_ne_zero 2 h)]
  ring

end LightDeflection.Release
