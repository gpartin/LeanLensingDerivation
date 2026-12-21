import LightDeflection.TurnGradient
noncomputable section
namespace LightDeflection.DirectTurn
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.Joint (Sample)
open LightDeflection.PulseInteractions (nextRate kickPsi kickChi dW)
open LightDeflection.PulseSource (point tangent input)
open LightDeflection.PulseDistance (radius radiusPos)
open LightDeflection.PulseFlyby (route)
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 800000

/-- A displacement perpendicular to the launch direction (0,1,1).
    The offset read by Joint.Shot changes by 2u, independently of a. -/
def move (a u : ℕ) (i : CubicSite) : CubicSite := i + ![(a:ℤ),(u:ℤ),-(u:ℤ)]

variable (a u : ℕ)

theorem inj : Function.Injective (move a u) := fun _ _ h => add_right_cancel h

theorem along (i : CubicSite) : depth (move a u i) = depth i := by
  simp [move,depth];ring

theorem across (i : CubicSite) : lateral (move a u i) = lateral i + 2*u := by
  simp [move,lateral];ring

theorem edge (i : CubicSite) (d : C19Neighbor) : nb (move a u i) d = move a u (nb i d) := by
  funext k
  simp only [move,stepAt,Pi.add_apply];ring

theorem symmetry (j i : CubicSite) :
    mirror (lateral (move a u j)) (move a u i) = move a u (mirror (lateral j) i) := by
  funext k
  fin_cases k <;> simp [mirror,lateral,move] <;> ring

theorem region (j : CubicSite) (n : ℕ) :
    reach (tandem (move a u j)) n = (reach (tandem j) n).image (move a u) := by
  induction n with
  | zero => simp [reach,tandem,back,edge]
  | succ n h =>
    rw [reach,h,reach,Dynamic.expand,Dynamic.expand,Finset.image_union]
    congr 1
    ext k
    simp only [Finset.mem_biUnion,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨_,⟨i,hi,rfl⟩,d,rfl⟩
      exact ⟨nb i d,⟨i,hi,d,rfl⟩,(edge a u i d).symm⟩
    · rintro ⟨_,⟨i,hi,d,rfl⟩,rfl⟩
      exact ⟨_,⟨i,hi,rfl⟩,d,edge a u i d⟩

def pull (q : Q) : Q := ⟨q.psi ∘ move a u,q.chi ∘ move a u⟩

theorem lapMove (v : CubicSite → C3) (i : CubicSite) :
    lap (v ∘ move a u) i = lap v (move a u i) := by
  funext k
  simp only [lap,scalarC19Laplacian,Function.comp_apply,
    ← show nb = infiniteGeometry.neighbor from rfl,edge]

theorem step (x y : Q) :
    advance Wave.tick (pull a u x) (pull a u y) = pull a u (advance Wave.tick x y) := by
  have w (i) : lap (W (pull a u y)) i = lap (W y) (move a u i) := lapMove a u (W y) i
  have c (i) : lap (pull a u y).chi i = lap y.chi (move a u i) := lapMove a u y.chi i
  apply congrArg₂ (fun p r => (⟨p,r⟩:Q)) <;> funext i
  · rw [w];rfl
  · rw [w,c];rfl

open LightDeflection.PulseWake (control)

theorem reference (j : CubicSite) (n : ℕ) :
    control j n = pull a u (control (move a u j) n) := by
  have init (m : ℕ) :
      Dynamic.join (depth j) (prepared exampleLaunch (Real.pi/3) (tandem j) m) (Stage2.history 0 m) =
      pull a u (Dynamic.join (depth (move a u j))
        (prepared exampleLaunch (Real.pi/3) (tandem (move a u j)) m) (Stage2.history 0 m)) := by
    have mem (i) : move a u i ∈ tandem (move a u j) ↔ i ∈ tandem j := by
      simp [tandem,back,edge,(inj a u).eq_iff]
    have ph (i) : (beam exampleLaunch (Real.pi/3) m).chi (move a u i) =
        (beam exampleLaunch (Real.pi/3) m).chi i := by
      have h : LeanDirac.latticePhase (Wave.scale (Real.pi/3) direction) (move a u i) =
          LeanDirac.latticePhase (Wave.scale (Real.pi/3) direction) i := by
        simp [LeanDirac.latticePhase,Wave.scale,Dynamic.direction,move,Fin.sum_univ_three]
        ring
      simp only [beam,Wave.history,h]
    apply congrArg₂ (fun p r => (⟨p,r⟩:Q)) <;> funext i <;>
      simp [Dynamic.join,along,prepared,mem,ph,vacuum,Stage2.history,Stage2.bodyHistory,
        V37WeakSourceBalance.rotatingLayers,Stage2.population,Stage2.radius]
  induction n using Nat.twoStepInduction with
  | zero => exact init 0
  | one => exact init 1
  | more n h k =>
    have f (l) : Stage1.FreelyEvolves Wave.tick (control l) := launched _ _ _ _ _
    rw [forced (f j) n,forced (f (move a u j)) n,h,k,step]

theorem amp (j : CubicSite) (n : ℕ) (i : CubicSite) :
    Carrier.amp (control (move a u j)) n (move a u i) = Carrier.amp (control j) n i :=
  congrArg (fun q : Q => q.chi i 0) (reference a u j n).symm

theorem energy (j : CubicSite) (N : ℕ) (t : ℤ) :
    Carrier.net (setup (move a u j)) 0 N t mass = Carrier.net (setup j) 0 N t mass := by
  change plane (reach (tandem (move a u j)) (N+1)) t mass _ =
    plane (reach (tandem j) (N+1)) t mass _
  rw [region,Flyby.plane,Flyby.plane,Finset.sum_image (inj a u).injOn]
  simp only [edge,along,Carrier.across,Carrier.flow,mass]
  have h := amp a u j
  unfold PulseWake.control at h
  simp only [h]


theorem responseStep (q x v : Q) :
    nextRate (pull a u q) (pull a u x) (pull a u v) = pull a u (nextRate q x v) := by
  have w (i) : lap (W (pull a u q)) i = lap (W q) (move a u i) := lapMove a u (W q) i
  have c (i) : lap (dW (pull a u q) (pull a u v)) i = lap (dW q v) (move a u i) :=
    lapMove a u (dW q v) i
  have e (i) : lap (pull a u v).chi i = lap v.chi (move a u i) := lapMove a u v.chi i
  apply congrArg₂ (fun p r => (⟨p,r⟩:Q)) <;> funext i k
  · simp only [advanceRow,kickPsi,w,c];rfl
  · simp only [advanceRow,kickChi,w,c,e];rfl

theorem response (j l : CubicSite) (n : ℕ) :
    tangent j (point l) n =
      pull a u (tangent (move a u j) (point (move a u l)) n) := by
  have pt (i) : point (move a u l) (move a u i) = point l i := by
    simp [point,(inj a u).eq_iff]
  have lapl (i) : radialLaplacian infiniteGeometry (point (move a u l)) (move a u i) =
      radialLaplacian infiniteGeometry (point l) i := by
    simp only [radialLaplacian,← show nb = infiniteGeometry.neighbor from rfl,edge,pt]
  have init (k : ℕ) : input j k (point l) =
      pull a u (input (move a u j) k (point (move a u l))) := by
    simp only [input,pull,Function.comp_def,along,PulseSource.psiInput,PulseSource.rotorInput,
      PulseSource.turnInput,PulseSource.densityInput,pt,lapl]
  induction n using Nat.twoStepInduction with
  | zero => exact init 0
  | one => exact init 1
  | more n h k => rw [tangent,tangent,h,k,reference a u j,responseStep]

theorem field (j l : CubicSite) (n : ℕ) (i : CubicSite) :
    PulseDistance.field (move a u j) (point (move a u l)) n (move a u i) =
      PulseDistance.field j (point l) n i := by
  simp only [PulseDistance.field,PulseSource.side,symmetry,response a u j,pull,Function.comp_apply]

structure Trial where
  p : Sample
  j : CubicSite
  run : p.x.j = setup j
  side : p.x.b = lateral j

variable (r : Trial)

theorem record (t : ℤ) :
    Carrier.net (setup (move a u r.j)) 0 r.p.x.N t mass =
      Carrier.net r.p.x.j 0 r.p.x.N t mass := by rw [energy,r.run]

theorem positive : 0 < lateral (move a u r.j) := by
  rw [across,← r.side]
  have h := r.p.positiveImpact
  omega

def sample : Sample where
  x := PulseTail.tandemShot (move a u r.j) r.p.x.N
  incoming := ⟨r.p.incoming.lo,r.p.incoming.hi,r.p.incoming.ordered,
    (record a u r r.p.incoming.lo).symm ▸ r.p.incoming.enter,(record a u r r.p.incoming.hi).symm ▸ r.p.incoming.leave⟩
  outgoing := ⟨r.p.outgoing.lo,r.p.outgoing.hi,r.p.outgoing.ordered,
    (record a u r r.p.outgoing.lo).symm ▸ r.p.outgoing.enter,(record a u r r.p.outgoing.hi).symm ▸ r.p.outgoing.leave⟩
  positiveImpact := positive a u r
  upstream := r.p.upstream
  downstream := r.p.downstream
  p := r.p.p
  smoothChange := r.p.smoothChange
  smoothAmount := r.p.smoothAmount
  impact := r.p.impact * (lateral (move a u r.j):ℝ) / r.p.x.b
  massScale := r.p.massScale
  impactPos := by
    have y := positive a u r
    have v := r.p.impactPos
    have z := r.p.positiveImpact
    positivity
  scalePos := r.p.scalePos

theorem aligned {n : ℕ} (h : Ranging.Aligned r.p n) :
    Ranging.Aligned (sample a u r) n := by
  refine ⟨h.refined,h.timePos,h.chart,h.positive,?_,h.scale⟩
  change r.p.impact * (lateral (move a u r.j):ℝ) / r.p.x.b =
    Ranging.unitLength n * (lateral (move a u r.j):ℝ)
  have z : (0:ℝ) < r.p.x.b := by exact_mod_cast r.p.positiveImpact
  rw [h.impact]; field_simp

theorem coeffMove (i : CubicSite) :
    PulseBalance.coeff (sample a u r) (fun _ => 1) (move a u i) =
      PulseBalance.coeff r.p (fun _ => 1) i := by
  have E (t) : PulseFlyby.energy (route (sample a u r)) (sample a u r).x.N t =
      PulseFlyby.energy (route r.p) r.p.x.N t := by
    rw [← PulseFlyby.energyEq,← PulseFlyby.energyEq]
    exact record a u r t
  funext d
  unfold PulseBalance.coeff
  simp only [edge,along,E]
  rfl

theorem responseMove (l : CubicSite) :
    (r.p.x.b:ℝ) * PulseDistance.coeff (sample a u r) (move a u r.j) (move a u l) =
      (lateral (move a u r.j):ℝ) * PulseDistance.coeff r.p r.j l := by
  have ag (n i) : PulseBalance.control (sample a u r) n (move a u i) =
      PulseBalance.control r.p n i := by
    unfold PulseBalance.control OpticalReflection.wave
    rw [r.run]
    exact amp a u r.j n i
  have off (i d) : Flyby.offset (sample a u r).x.b (move a u i) d = Flyby.offset r.p.x.b i d := by
    change Flyby.offset (lateral (move a u r.j)) _ _ = _
    simp only [Flyby.offset,arm,edge,across,r.side,Int.cast_add]
    ring
  have screen : OpticalReflection.screen (sample a u r).x =
      (OpticalReflection.screen r.p.x).image (move a u) := by
    unfold OpticalReflection.screen
    rw [r.run]
    exact region a u r.j _
  unfold PulseDistance.coeff PulseDistance.read PulseBalance.agg
  rw [screen,Finset.sum_image (inj a u).injOn,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [PulseBalance.lever,coeffMove,off]
  simp only [OpticalReflection.transfer,OpticalReflection.link,
    edge,ag,field,show (sample a u r).x.N = r.p.x.N from rfl,
    show (sample a u r).x.b = lateral (move a u r.j) from rfl]
  ring

/-- Full accumulated response on the translated launch. All the dynamical
    coefficients are those of one control, including every return. -/
theorem direct :
    Passage.beam (sample a u r) =
      ∑ i ∈ PulseDistance.left r.p r.j,
        ((lateral (move a u r.j):ℝ) * greenDiff (lateral (move a u r.j)) (move a u i)) *
          (PulseDistance.coeff r.p r.j i / r.p.x.b) := by
  have left : PulseDistance.left (sample a u r) (move a u r.j) =
      (PulseDistance.left r.p r.j).image (move a u) := by
    unfold PulseDistance.left PulseDistance.domain
    rw [region]
    change Finset.filter _ (Finset.image _ (reach (tandem r.j) (2*r.p.x.N+3+1))) = _
    ext x
    simp only [Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨⟨i,hi,rfl⟩,lt⟩
      exact ⟨i,⟨hi,by simpa only [across,add_lt_add_iff_right] using lt⟩,rfl⟩
    · rintro ⟨i,⟨hi,lt⟩,rfl⟩
      exact ⟨⟨_,hi,rfl⟩,by simpa only [across,add_lt_add_iff_right] using lt⟩
  rw [PulseDistance.kernel _ (move a u r.j) rfl rfl,left,Finset.sum_image (inj a u).injOn]
  refine Finset.sum_congr rfl fun i _ => ?_
  have z : (0:ℝ) < r.p.x.b := by exact_mod_cast r.p.positiveImpact
  rw [← mul_div_assoc,eq_div_iff z.ne']
  linear_combination greenDiff (lateral (move a u r.j)) (move a u i) * responseMove a u r i

/-- No fixed finite accumulated record can have a nonzero inverse-impact
    coefficient when distance is taken to infinity first. This also covers
    displacements in the unrecorded transverse direction. -/
theorem finiteLimit :
    Tendsto (fun v : ℕ × ℕ => Passage.beam (sample v.1 v.2 r)) cofinite (𝓝 0) := by
  obtain ⟨C,cp,h⟩ := PulseArm.sharp
  have lim (i : CubicSite) (hi : i ∈ PulseDistance.left r.p r.j) :
      Tendsto (fun v : ℕ × ℕ =>
        ((lateral (move v.1 v.2 r.j):ℝ) *
          greenDiff (lateral (move v.1 v.2 r.j)) (move v.1 v.2 i)) *
          (PulseDistance.coeff r.p r.j i / r.p.x.b)) cofinite (𝓝 0) := by
    have injV : Function.Injective (fun v : ℕ × ℕ => move v.1 v.2 i) := by
      intro v w eq
      have a := congrFun eq 0
      have b := congrFun eq 1
      simp [move] at a b
      exact Prod.ext a b
    have rad : Tendsto (fun v : ℕ × ℕ => radius (move v.1 v.2 i)) cofinite atTop := by
      refine tendsto_atTop_mono (f:=fun v : ℕ × ℕ => latticeRadius (move v.1 v.2 i))
        (fun v => ?_) (lattice_radius_tendsto.comp injV.tendsto_cofinite)
      unfold radius;linarith
    have bound := (tendsto_const_nhds (x:=C * PulseArm.gap (lateral r.j) i)).div_atTop rad
    have core : Tendsto (fun v : ℕ × ℕ => (lateral (move v.1 v.2 r.j):ℝ) *
        greenDiff (lateral (move v.1 v.2 r.j)) (move v.1 v.2 i)) cofinite (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds bound
      · intro v
        have p := positive v.1 v.2 r
        have l : lateral (move v.1 v.2 i) < lateral (move v.1 v.2 r.j) := by
          simpa only [across,add_lt_add_iff_right] using (Finset.mem_filter.mp hi).2
        exact mul_nonneg (by positivity) (sub_nonneg.mpr (greenOrder p _ l).le)
      · intro v
        have p := positive v.1 v.2 r
        have l : lateral (move v.1 v.2 i) < lateral (move v.1 v.2 r.j) := by
          simpa only [across,add_lt_add_iff_right] using (Finset.mem_filter.mp hi).2
        have g : PulseArm.gap (lateral r.j) i =
            PulseArm.gap (lateral (move v.1 v.2 r.j)) (move v.1 v.2 i) := by
          simp [PulseArm.gap,across]
        dsimp only
        rw [g]
        have rr := radiusPos (move v.1 v.2 i)
        have gp : 0 < PulseArm.gap (lateral (move v.1 v.2 r.j)) (move v.1 v.2 i) :=
          lt_of_lt_of_le zero_lt_one (PulseArm.gapPos l)
        refine (mul_le_mul_of_nonneg_left (h p l) (by positivity :
          (0:ℝ) ≤ lateral (move v.1 v.2 r.j))).trans ?_
        field_simp
        linarith
    simpa only [zero_mul] using core.mul_const (PulseDistance.coeff r.p r.j i / r.p.x.b)
  simp only [direct]
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum _ lim

/-- Give the physical readout its original units, with the same matter
    denominator for every offset. Positivity is imposed explicitly. -/
def value (r : Trial) (ω : ℝ) (a u : ℕ) :=
  Joint.optical (sample a u r) ω / Joint.material r.p

theorem reading (ω : ℝ) :
    value r ω a u = (r.p.impact / r.p.x.b / Joint.material r.p) *
      Passage.beam (sample a u r) := by
  rw [value,PulseFlyby.measuredSample]
  have e : Passage.beam (sample a u r) = (lateral (move a u r.j):ℝ) *
      PulseFlyby.turn (route (sample a u r)) (sample a u r).x.N := rfl
  rw [e]
  change r.p.impact * _ / (r.p.x.b:ℝ) * _ / _ = _
  ring

theorem valueLimit (ω : ℝ) (v : ℕ → ℕ × ℕ) (hv : Function.Injective v) :
    Tendsto (fun n => value r ω (v n).1 (v n).2) atTop (𝓝 0) := by
  have h := ((finiteLimit r).comp (hv.tendsto_cofinite.mono_left
    (show (atTop : Filter ℕ) ≤ cofinite from by rw [Nat.cofinite_eq_atTop]))).const_mul
    (r.p.impact / r.p.x.b / Joint.material r.p)
  rw [mul_zero] at h
  simp only [reading]
  exact h

theorem sameImpact : (sample a 0 r).impact = r.p.impact := by
  change r.p.impact * (lateral (move a 0 r.j):ℝ) / r.p.x.b = _
  have h : (0:ℝ) < r.p.x.b := by exact_mod_cast r.p.positiveImpact
  simp only [across, Nat.cast_zero,mul_zero,add_zero,← r.side]
  field_simp

/-- Alignment by itself permits arbitrarily small ratios without
    changing the reported impact, flight planes, exposure or probe. -/
theorem sameReadingZero (q : ℕ → Trial) (ω : ℕ → ℝ) (mesh : ℕ → ℕ)
    (valid : ∀ k, Ranging.Aligned (q k).p (mesh k))
    (positiveMass : ∀ k, 0 < Joint.material (q k).p) :
    ∃ a : ℕ → ℕ, (∀ k, k ≤ a k ∧ Ranging.Aligned (sample (a k) 0 (q k)) (mesh k) ∧
      (sample (a k) 0 (q k)).impact = (q k).p.impact ∧
      Joint.material (sample (a k) 0 (q k)) = Joint.material (q k).p ∧
      0 < Joint.material (sample (a k) 0 (q k))) ∧
      Tendsto (fun k => Joint.optical (sample (a k) 0 (q k)) (ω k) /
        Joint.material (sample (a k) 0 (q k))) atTop (𝓝 0) := by
  have ex (k : ℕ) : ∃ n : ℕ, k ≤ n ∧ |value (q k) (ω k) n 0| ≤ ((k:ℝ)+1)⁻¹ := by
    have h := valueLimit (q k) (ω k) (fun n => (n,0)) (fun _ _ h => congrArg Prod.fst h)
    obtain ⟨n,hn,e⟩ := ((eventually_ge_atTop k).and
      (Metric.tendsto_nhds.mp h _ (show 0 < ((k:ℝ)+1)⁻¹ by positivity))).exists
    rw [Real.dist_eq,sub_zero] at e
    exact ⟨n,hn,e.le⟩
  choose a ha using ex
  refine ⟨a,fun k => ⟨(ha k).1,aligned _ _ _ (valid k),sameImpact _ _,rfl,positiveMass k⟩,?_⟩
  have lim : Tendsto (fun k : ℕ => ((k:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (f:=fun k : ℕ => (k:ℝ)) (g:=fun k : ℕ => (k:ℝ)+1)
      (fun k => by linarith) tendsto_natCast_atTop_atTop)
  apply squeeze_zero_norm _ lim
  intro k
  rw [Real.norm_eq_abs]
  exact (ha k).2

/-- The growing impact label for a displacement along the measured direction. -/
def B (r : Trial) (n : ℕ) : ℝ := lateral (move 0 n r.j)

theorem remote : Tendsto (B r) atTop atTop := by
  refine tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ)) (fun n => ?_) tendsto_natCast_atTop_atTop
  unfold B
  rw [across,← r.side]
  exact_mod_cast (show (n:ℤ) ≤ r.p.x.b + 2*n by have h := r.p.positiveImpact;omega)

theorem radial (i : CubicSite) :
    Tendsto (fun n => latticeRadius (move 0 n i) / B r n) atTop (𝓝 (Real.sqrt (1/2))) := by
  have v (x : ℝ) : Tendsto (fun n => x / B r n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (remote r)
  have a : Tendsto (fun n : ℕ => (n:ℝ) / B r n) atTop (𝓝 (1/2)) := by
    have h := ((v (lateral r.j)).const_sub 1).div_const 2
    rw [sub_zero] at h
    apply h.congr
    intro n
    have bp : 0 < B r n := by unfold B; exact_mod_cast positive 0 n r
    have k : B r n = (lateral r.j:ℝ) + 2*n := by unfold B;rw [across];push_cast;rfl
    field_simp
    linarith
  have h := (((v (i 0)).pow 2).add (((v (i 1)).add a).pow 2)).add (((v (i 2)).sub a).pow 2)
  norm_num at h
  have z := h.sqrt
  apply z.congr
  intro n
  have bp : 0 < B r n := by unfold B;exact_mod_cast positive 0 n r
  have k : (latticeRadius (move 0 n i) / B r n)^2 =
      ((i 0:ℝ)/B r n)^2 + ((i 1:ℝ)/B r n + n/B r n)^2 +
      ((i 2:ℝ)/B r n - n/B r n)^2 := by
    rw [div_pow,PulseDistance.normSq]
    simp [move]
    ring
  rw [← k,Real.sqrt_sq (div_nonneg (lattice_radius_nonnegative _) bp.le)]

/-- Exact leading signed Green contrast in a fixed record. -/
theorem contrastLimit (i : CubicSite) (hi : lateral i < lateral r.j) :
    Tendsto (fun n => B r n ^ 2 * greenDiff (lateral (move 0 n r.j)) (move 0 n i))
      atTop (𝓝 (2 * Real.sqrt 2 * PulseDistance.scale * PulseArm.gap (lateral r.j) i)) := by
  let d := PulseArm.gap (lateral r.j) i
  let x := fun n => move 0 n i
  let b := fun n => lateral (move 0 n r.j)
  have p (n) : 0 < b n := positive 0 n r
  have l (n) : lateral (x n) < b n := by
    simpa only [x,b,across,add_lt_add_iff_right] using hi
  have bp (n) : 0 < B r n := by unfold B;exact_mod_cast positive 0 n r
  have gap (n) : PulseArm.gap (b n) (x n) = d := by simp [d,x,b,PulseArm.gap,across]
  have dp : 0 < d := lt_of_lt_of_le zero_lt_one (PulseArm.gapPos hi)
  let t := Real.sqrt (1/2)
  have tp : 0 < t := by unfold t;positivity
  have inv : Tendsto (fun n => 1/B r n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (remote r)
  have y : Tendsto (fun n => latticeRadius (mirror (b n) (x n)) / B r n) atTop (𝓝 t) := by
    simp only [b,x,symmetry]
    exact radial r _
  have f := radial r i
  have den := ((f.add inv).mul (y.add inv)).mul (f.add y)
  have shape : Tendsto (fun n => TurnGradient.shape (TurnGradient.args (B r n) (b n) (x n)))
      atTop (𝓝 (2 * Real.sqrt 2 * PulseDistance.scale)) := by
    have z := (tendsto_const_nhds (x:=2*PulseDistance.scale)).div den (by positivity)
    have e : 2*PulseDistance.scale / ((t+0)*(t+0)*(t+t)) =
        2*Real.sqrt 2*PulseDistance.scale := by
      have k : Real.sqrt 2 * t = 1 := by
        unfold t
        rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)];norm_num
      have u : t^2 = 1/2 := Real.sq_sqrt (by norm_num)
      rw [div_eq_iff (by positivity)]
      linear_combination -2*PulseDistance.scale*k - 4*Real.sqrt 2*PulseDistance.scale*t*u
    rw [e] at z
    exact z
  have main : Tendsto (fun n => B r n ^ 2 * PulseDistance.contrast (b n) (x n)) atTop
      (𝓝 (2 * Real.sqrt 2 * PulseDistance.scale * d)) := by
    apply (shape.mul_const d).congr
    intro n
    rw [TurnGradient.shapeLaw (bp n) (p n) (l n),gap]
    change _ = B r n ^ 2 * (_ * (B r n * d / B r n ^ 3))
    have v := bp n
    field_simp
  have far : Tendsto (fun n => radius (x n)) atTop atTop := by
    have injX : Function.Injective x := by
      intro m n eq
      have z := congrFun eq 1
      simpa [x,move] using z
    apply tendsto_atTop_mono (f:=fun n => latticeRadius (x n)) (fun n => by unfold radius;linarith)
    exact lattice_radius_tendsto.comp (injX.tendsto_cofinite.mono_left (by rw [Nat.cofinite_eq_atTop]))
  have er : Tendsto (fun n => B r n ^ 2 *
      (greenDiff (b n) (x n) - PulseDistance.contrast (b n) (x n))) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨M,h⟩ := TurnGradient.uniformGradient (show 0 < ε/(8*d) by positivity)
    have tl : 1/4 < Real.sqrt (1/2) := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2),Real.sqrt_nonneg (1/2)]
    filter_upwards [far.eventually (eventually_ge_atTop M),f.eventually (lt_mem_nhds tl)] with n hn q
    have v := bp n
    have k : B r n < 4 * radius (x n) := by
      rw [lt_div_iff₀ v] at q
      unfold radius x
      linarith
    have m := radiusPos (x n)
    have u := h hn (p n) (l n)
    rw [PulseArm.gain,TurnGradient.leading,← sub_mul,abs_mul,abs_of_pos m,PulseArm.fraction,gap] at u
    rw [Real.dist_eq,sub_zero,abs_mul,abs_of_pos (pow_pos v 2)]
    change _ ≤ ε / (8*d) * (d / (B r n + radius (x n))) at u
    rw [← mul_div_cancel_right₀ |greenDiff (b n) (x n) - PulseDistance.contrast (b n) (x n)| m.ne']
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right u m.le) (sq_nonneg _)) ?_
    field_simp
    nlinarith
  have c := er.add main
  rw [zero_add] at c
  apply c.congr
  intro n
  dsimp [x,b]
  ring

/-- Direct deflection at fixed cutoff. The coefficient of the inverse
    square is the signed first lateral moment of the full response. -/
def moment (r : Trial) :=
  ∑ i ∈ PulseDistance.left r.p r.j,
    PulseArm.gap (lateral r.j) i * (PulseDistance.coeff r.p r.j i / r.p.x.b)

theorem accumulated :
    Tendsto (fun n => B r n ^ 2 * PulseFlyby.turn (route (sample 0 n r)) r.p.x.N)
      atTop (𝓝 (2 * Real.sqrt 2 * PulseDistance.scale * moment r)) := by
  have h := tendsto_finsetSum (PulseDistance.left r.p r.j)
    (fun i hi => (contrastLimit r i (Finset.mem_filter.mp hi).2).mul_const
      (PulseDistance.coeff r.p r.j i / r.p.x.b))
  simp only [moment,Finset.mul_sum,← mul_assoc]
  apply h.congr
  intro n
  have e : Passage.beam (sample 0 n r) =
      B r n * PulseFlyby.turn (route (sample 0 n r)) r.p.x.N := rfl
  rw [show B r n ^ 2 * PulseFlyby.turn (route (sample 0 n r)) r.p.x.N =
      B r n * Passage.beam (sample 0 n r) by rw [e];ring,direct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold B
  ring

end LightDeflection.DirectTurn

