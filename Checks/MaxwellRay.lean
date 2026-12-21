import LightDeflection.BranchID
import LightDeflection.StandardFrame
import LightDeflection.Phase

noncomputable section
namespace LightDeflection.MaxwellRay
open LeanMetric hiding stiffness
open LeanMetric.Rays LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic hiding ratio
open LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes hiding A B
open LightDeflection.PulseSpeed
open LightDeflection.MaxwellReuse
open LightDeflection.PulseComparison
open LightDeflection.ModeIndex
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1200000

/- Single-mode, first-order geometrical optics. The carrier is exp(i(k D - y n)),
   D=i₁+i₂, B=i₁-i₂. Take tangent amplitudes in the order χ, Ψ.
   This is a ray model, not a scattering theorem for the two-site pulse. -/

abbrev carrier := BranchID.light
def areaW (y : ℝ) := stiffness y - 1
def share (y : ℝ) := areaW y / stiffness y
def drag (y : ℝ) := share y * ClockBend.factor
def localSlope (y : ℝ) := χref * indexRate y
def net (y : ℝ) := localSlope y - drag y / velocity y

/-- Project the local material part of the rotating matrix onto (1, ratio).
    At a simple kernel the derivative of the polarization drops out. -/
def material (i : CubicSite) (y s : ℝ) :=
  a y + (ratio y)^2 * beat i y s -
  t₀ * (ModeIndex.first i s - 2 * ModeIndex.cross i s * ratio y +
    second i s * (ratio y)^2)

theorem materialRate {i : CubicSite} (hi : i ≠ 0) (y : ℝ) :
    HasDerivAt (material i y) (ModeIndex.drive y * c19SliceKernel i) 0 := by
  obtain ⟨da,db,dm,dv⟩ := rates hi y
  convert ((dv.const_mul ((ratio y)^2)).const_add (a y)).sub
    (((da.sub ((dm.const_mul 2).mul_const (ratio y))).add
      (db.mul_const ((ratio y)^2))).const_mul t₀) using 1
  · rfl
  · unfold ModeIndex.drive; ring

theorem kernelProjection (u v m z dz : ℝ) (hu : u + m*z = 0) (hv : m + v*z = 0) :
    u + 2*m*z + v*z^2 = 0 ∧ 2*m*dz + 2*v*z*dz = 0 := by
  constructor
  · linear_combination hu + z*hv
  · linear_combination 2*dz*hv

theorem carrierKernel (dz : ℝ) :
    rowA carrier + 2*mix0*ratio carrier + rowB carrier*(ratio carrier)^2 = 0 ∧
    2*mix0*dz + 2*rowB carrier*ratio carrier*dz = 0 := by
  obtain ⟨_,m,g⟩ := rowIdentities BranchID.populated.1.2.2
  apply kernelProjection
  · rw [m,g];ring
  · rw [m];ring

theorem temporalRate (y : ℝ) :
    HasDerivAt (fun x => LeanMetric.shift alpha (-x) + (ratio y)^2 * LeanMetric.shift beta (-x))
      (-2 * speedWeight y) y := by
  convert (derivativeRow alpha y).add ((derivativeRow beta y).const_mul ((ratio y)^2)) using 1
  unfold speedWeight; ring

/-- The χ-only term carries k, the signed area term carries k plus link phase.
    This is the contraction of the two spatial rows in LeanMetric.rotating. -/
def spatial (y k r : ℝ) := dt^2 * symbol k + areaW y * (dt^2 * symbol (k+r))

theorem linkLaw {i j : CubicSite} (hi : i ≠ 0) (hj : j ≠ 0) (n : ℕ) :
    HasDerivAt (ModeIndex.rotation i j n)
      ((n:ℂ) * ↑(-ClockBend.factor * (Matter.dclock j - Matter.dclock i)) * Complex.I) 0 := by
  have h := relativeRate hi hj n
  rw [ClockBend.spinLaw,ClockBend.spinLaw,← mul_sub] at h
  exact h

theorem spatialRate (y p q : ℝ) :
    HasDerivAt (fun s : ℝ => spatial y (pivot+s*p) (s*q))
      (slopeK * (stiffness y * p + areaW y * q)) 0 := by
  have h : HasDerivAt (fun k => dt^2 * symbol k) slopeK pivot := by
    simp_rw [diagonal]
    have d := hasDerivAt_id' pivot
    convert (((d.cos.const_sub 1).const_mul 32).add
      (((d.const_mul 2).cos.const_sub 1).const_mul 4)).const_mul (dt^2) using 1
    unfold slopeK;ring
  have d := ((hasDerivAt_id' (0:ℝ)).mul_const p).const_add pivot
  have e : HasDerivAt (fun x : ℝ => pivot + x*p + x*q) (1*p+1*q) 0 := d.add ((hasDerivAt_id' (0:ℝ)).mul_const q)
  have h1 := h
  have h2 := h
  rw [show pivot = pivot + 0*p from by ring] at h1
  rw [show pivot = pivot + 0*p + 0*q from by ring] at h2
  have u := h1.comp 0 d
  have w := h2.comp 0 e
  convert u.add (w.const_mul (areaW y)) using 1
  · rfl
  · unfold areaW; ring

def oblique (k p : ℝ) := LeanDirac.c19TransportSymbol ![0,k+p,k-p]
theorem plane (k p : ℝ) :
    oblique k p = 32*(1-Real.cos k * Real.cos p) + 4*(1-Real.cos (2*k)) +
      4*(1-Real.cos (2*p)) := by
  unfold oblique LeanDirac.c19TransportSymbol
  simp_rw [LeanDirac.c19Character,LeanDirac.normSq_one_sub_exp_I]
  norm_num [LeanDirac.C19Neighbor,LeanDirac.c19PhaseAngle,LeanDirac.c19Coord,
    LeanDirac.c19Weight,Fin.sum_univ_succ]
  ring_nf
  simp only [Real.cos_neg,Real.cos_add,Real.sin_neg,Real.cos_sub]
  ring

/-- Partial derivatives in depth and lateral wavenumber at the reference pitch. -/
def side (p : ℝ) := dt^2 * (32*Real.cos pivot * Real.sin p + 8*Real.sin (2*p))
def bendScale := dt^2 * 32 / slopeK

theorem sideLaw (p : ℝ) :
    HasDerivAt (fun x => dt^2 * oblique pivot x) (side p) p := by
  simp_rw [plane]
  have d := hasDerivAt_id' p
  convert (((((d.cos).const_mul (Real.cos pivot)).const_sub 1).const_mul 32).add_const
      (4*(1-Real.cos (2*pivot))) |>.add
      (((d.const_mul 2).cos.const_sub 1).const_mul 4)).const_mul (dt^2) using 1
  unfold side; ring

theorem sideRate : HasDerivAt side (dt^2 * 32) 0 := by
  have d := hasDerivAt_id' (0:ℝ)
  convert ((d.sin.const_mul (32*Real.cos pivot)).add
    ((d.const_mul 2).sin.const_mul 8)).const_mul (dt^2) using 1
  · rfl
  rw [pivot,Real.cos_pi_div_three]
  norm_num

theorem vpos : 0 < velocity carrier :=
  lt_trans (by norm_num) (lowBound BranchID.populated.1)

theorem kpos : 0 < slopeK := by linarith [slopeBounds.1]

/-- d is the fractional clock reduction per unit source. q is its
    directional derivative. w is the time derivative of the phase correction,
    hence minus the perturbation of the rotating frequency. -/
def shellRate (y d n q w p : ℝ) :=
  (-2*speedWeight y)*(-w) + ModeIndex.drive y * (χref*d) -
    slopeK * (stiffness y * p + areaW y * (-ClockBend.factor*n*q))

theorem transport (d n q w p : ℝ) :
    shellRate carrier d n q w p = 0 ↔
    p + w / velocity carrier = localSlope carrier * d + drag carrier*n*q := by
  have hs : 0 < stiffness carrier := by linarith [stiff carrier]
  have hk := kpos
  have ht : 0 < -2*speedWeight carrier := by
    linarith only [(smallWeight BranchID.populated.1).2]
  unfold shellRate velocity localSlope drag share indexRate
  field_simp
  constructor <;> intro h <;> linear_combination -h

/-- Remove the spatially varying phase of the area term. This step
    contributes a time derivative, even for a static clock profile. -/
theorem reduced (d n q w p : ℝ) :
    shellRate carrier d n q w p = 0 ↔
    p - drag carrier*n*q + (w - drag carrier*d) / velocity carrier = net carrier * d := by
  rw [transport,net]
  constructor <;> intro h <;> linear_combination h

/-- Projected spatial derivative in the transverse direction divided by
    the unperturbed forward derivative. Zero initial transverse velocity
    removes the first variation of the denominator. -/
def tangent (y p r s : ℝ) :=
  (side (s*p) + areaW y * side (s*(p+r))) / (slopeK * stiffness y)

theorem tilt (y p r : ℝ) :
    HasDerivAt (tangent y p r) (bendScale * (p + share y*r)) 0 := by
  have d (a : ℝ) : HasDerivAt (fun s : ℝ => side (s*a)) (dt^2*32*(1*a)) 0 := by
    have h : HasDerivAt side (dt^2*32) ((0:ℝ)*a) := by rw [zero_mul];exact sideRate
    have e := h.comp 0 ((hasDerivAt_id' (0:ℝ)).mul_const a)
    exact e
  convert ((d p).add ((d (p+r)).const_mul (areaW y))).div_const (slopeK * stiffness y) using 1
  · rfl
  have hs : 0 < stiffness y := by linarith [stiff y]
  have hk := kpos
  unfold bendScale share areaW
  field_simp
  ring

theorem tiltLink (p q n : ℝ) :
    deriv (tangent carrier p (-ClockBend.factor*n*q)) 0 =
        bendScale * (p - drag carrier*n*q) := by
  rw [(tilt _ _ _).deriv];unfold drag;ring

/-- The ray time is in update units. Distance variables share a single
    far-field scale along the two orthogonal equal-length diagonals. -/
def ticks (L z : ℝ) := (z+L) / velocity carrier
def dent (b z : ℝ) := mu / dist b z
def wave (L b z : ℝ) :=
  correction (net carrier) mu b L z + drag carrier * ticks L z * dent b z

theorem dentAlong {b : ℝ} (hb : 0 < b) (z : ℝ) :
    DifferentiableAt ℝ (dent b) z := by
  have h : DifferentiableAt ℝ (dist b) z :=
    ((differentiableAt_const (b^2)).add (((hasDerivAt_id' z).differentiableAt).pow 2)).sqrt
      (show b^2+z^2 ≠ 0 by positivity)
  exact (differentiableAt_const _).div h (dist_pos hb z).ne'

theorem dentAcross {b : ℝ} (hb : 0 < b) (z : ℝ) :
    DifferentiableAt ℝ (fun x => dent x z) b := by
  have h : DifferentiableAt ℝ (fun x => dist x z) b :=
    ((((hasDerivAt_id' b).differentiableAt).pow 2).add_const (z^2)).sqrt
      (show b^2+z^2 ≠ 0 by positivity)
  exact (differentiableAt_const _).div h (dist_pos hb z).ne'

/-- Along dz/dn=v the phase derivative is p+w/v. -/
def alongRate (L b z : ℝ) := localSlope carrier * dent b z +
  drag carrier * ticks L z * deriv (dent b) z

theorem linkPrimitive {b : ℝ} (hb : 0 < b) (L z : ℝ) :
    HasDerivAt (fun x => drag carrier * ticks L x * dent b x)
      (drag carrier * (1 / velocity carrier) * dent b z +
       drag carrier * ticks L z * deriv (dent b) z) z :=
  ((((hasDerivAt_id' z).add_const L).div_const (velocity carrier)).const_mul
    (drag carrier)).mul (dentAlong hb z).hasDerivAt

theorem waveLaw {b : ℝ} (hb : 0 < b) (L : ℝ) :
    wave L b (-L) = 0 ∧ ∀ z, HasDerivAt (wave L b) (alongRate L b z) z := by
  refine ⟨by simp [wave,correction,ticks],fun z => ?_⟩
  convert (LightDeflection.gradient (net carrier) mu L z hb).1.add (linkPrimitive hb L z) using 1
  · rfl
  unfold alongRate net dent
  ring

theorem uniqueWave {b : ℝ} (hb : 0 < b) (L : ℝ) (f : ℝ → ℝ)
    (init : f (-L) = 0) (law : ∀ z, HasDerivAt f (alongRate L b z) z) :
    f = wave L b := by
  let u := fun z => f z - drag carrier * ticks L z * dent b z
  have h : u = correction (net carrier) mu b L := by
    apply uniqueCorrection _ _ _ hb u (by simp [u,init,ticks])
    intro z
    convert (law z).sub (linkPrimitive hb L z) using 1
    unfold alongRate net dent;ring
  funext z
  exact sub_eq_iff_eq_add.mp (congrFun h z)

def angleSlope (L b z : ℝ) :=
  deriv (tangent carrier (deriv (fun x => wave L x z) b)
    (-ClockBend.factor * ticks L z * deriv (fun x => dent x z) b)) 0

/-- The endpoint link contribution cancels the endpoint tilt of the phase.
    The time derivative survives inside net. -/
theorem headingLaw {b : ℝ} (hb : 0 < b) (L z : ℝ) :
    angleSlope L b z = bendScale * Rays.heading (net carrier) mu b L z := by
  have d := (LightDeflection.gradient (net carrier) mu L z hb).2.add
    ((dentAcross hb z).hasDerivAt.const_mul (drag carrier * ticks L z))
  unfold angleSlope
  rw [tiltLink]
  have e : deriv (fun x => wave L x z) b =
      Rays.heading (net carrier) mu b L z +
        drag carrier * ticks L z * deriv (fun x => dent x z) b := d.deriv
  rw [e,add_sub_cancel_right]

def inward (L b : ℝ) := b / mu * (angleSlope L b (-L) - angleSlope L b L)
def coefficientIn := 2 * bendScale * net carrier

theorem flyby {b : ℝ} (hb : 0 < b) :
    Tendsto (fun L => inward L b) atTop (𝓝 coefficientIn) := by
  have h := ((LightDeflection.distant (net carrier) mu b).const_mul bendScale).neg.const_mul (b / mu)
  have hv := mu_pos
  rw [show b / mu * -(bendScale * -(2 * net carrier * mu / b)) = coefficientIn by
    unfold coefficientIn; field_simp] at h
  apply h.congr
  intro L
  rw [inward,headingLaw hb,headingLaw hb,(Rays.incoming _ _ _ _).2,mul_zero,zero_sub,
    (LightDeflection.angleRate _ _ _ _).deriv]

theorem sign : coefficientIn < 0 := by
  have hs : 1 ≤ stiffness carrier := stiff _
  have ha : 0 ≤ areaW carrier := sub_nonneg.mpr hs
  have hd : 0 ≤ drag carrier :=
    mul_nonneg (div_nonneg ha (by linarith : 0 ≤ stiffness carrier)) ClockBend.factorPos.le
  have hl : localSlope carrier < 0 := mul_neg_of_pos_of_neg
    (show 0 < χref by norm_num) (ModeIndex.signs BranchID.populated.1 BranchID.populated.2).1
  have hn : net carrier < 0 := sub_neg.mpr (lt_of_lt_of_le hl (div_nonneg hd vpos.le))
  have hk := kpos
  exact mul_neg_of_pos_of_neg (by unfold bendScale dt; positivity) hn

/-- Exact first variation at a site, expressed as a sum of partial
    derivatives. The continuum ray model substitutes the directional
    derivative q of the measured clock for the local bond difference. -/
theorem fromFields {i : CubicSite} (hi : i ≠ 0) (n q w p : ℝ) :
    deriv (fun x => LeanMetric.shift alpha (-x) +
      (ratio carrier)^2 * LeanMetric.shift beta (-x)) carrier * (-w) +
    deriv (material i carrier) 0 -
    deriv (fun s => spatial carrier (pivot+s*p) (s*(-ClockBend.factor*n*q))) 0 = 0 ↔
    p + w / velocity carrier =
      localSlope carrier * Matter.dclock i + drag carrier*n*q := by
  rw [(temporalRate _).deriv,(materialRate hi _).deriv,(spatialRate _ _ _).deriv,
    ← transport,shellRate, Matter.dclock,show χref * (c19SliceKernel i / χref) = c19SliceKernel i by field_simp]

theorem calibrated (n : ℕ) (a : ℕ → ℝ) (i : ℕ → Stage2.Site)
    (ha : ∀ j, 0 < a j) (mesh : Tendsto a atTop (𝓝 0))
    {b : ℝ} (hb : 0 < b) (z : ℝ)
    (sep : Tendsto (fun j => a j*latticeRadius (i j)) atTop (𝓝 (dist b z))) :
    Tendsto (fun j => deriv (fun s => waveNumber (i j) carrier 1 (s/a j)) 0)
      atTop (𝓝 (localSlope carrier * dent b z)) ∧
    Tendsto (fun j => deriv (fun s => 1-Stage2.relativeDent (s/a j) n (i j)) 0)
      atTop (𝓝 (-dent b z)) := by
  have hd := dist_pos hb z
  refine ⟨?_,(Standard.pointScales n a i ha mesh hd sep).1⟩
  apply ((Stage2.continuum_point n a i ha mesh hd sep).const_mul (localSlope carrier)).congr'
  filter_upwards [sep.eventually (lt_mem_nhds hd)] with j hj
  have hi : i j ≠ 0 := by
    intro he
    have hz : latticeRadius 0 = 0 := by unfold latticeRadius;simp;rfl
    change 0 < a j * latticeRadius (i j) at hj
    rw [he,hz,mul_zero] at hj
    exact lt_irrefl _ hj
  have dc := (Stage2.measured_point_response n).2.1 (i j)
  have dk := waveSlope hi (show Forward carrier 1 from Or.inl ⟨BranchID.populated.1,rfl⟩)
  have du := (hasDerivAt_id' (0:ℝ)).div_const (a j)
  rw [← show (0:ℝ)/a j = 0 from zero_div _] at dc dk
  have h1 := dc.comp 0 du
  have h2 := dk.comp 0 du
  simp only [Function.comp_def] at h1 h2
  rw [h1.deriv,h2.deriv,localSlope]
  field_simp

/-- Linear single-mode eikonal on the undeflected characteristic.
    No prescribed angle or sign. Initial phase is common across the wavefront.
    p,w are the longitudinal and temporal phase derivatives. -/
def Ray (F : ℝ → ℝ → ℝ) (L : ℝ) : Prop :=
  ∀ b, 0 < b → F b (-L) = 0 ∧ ∀ z, ∃ p w : ℝ,
    HasDerivAt (F b) (p + w / velocity carrier) z ∧
    shellRate carrier (dent b z) (ticks L z) (deriv (dent b) z) w p = 0

theorem existsRay (L : ℝ) : Ray (wave L) L := by
  intro b hb
  obtain ⟨h,g⟩ := waveLaw hb L
  refine ⟨h,fun z => ⟨alongRate L b z,0,?_,?_⟩⟩
  · simpa using g z
  · rw [transport,zero_div,add_zero];rfl

theorem determined {F : ℝ → ℝ → ℝ} {L : ℝ} (h : Ray F L) {b : ℝ} (hb : 0 < b) :
    F b = wave L b := by
  apply uniqueWave hb L _ (h b hb).1
  intro z
  obtain ⟨p,w,hp,e⟩ := (h b hb).2 z
  rw [transport] at e
  rw [e] at hp
  exact hp

/-- Perturbing either far ruler cannot change the linear turn when
    its control scale is shared and the control turn is zero. -/
theorem ruler {r t u : ℝ → ℝ} {k j a : ℝ}
    (dr : HasDerivAt r k 0) (dt' : HasDerivAt t j 0) (du : HasDerivAt u a 0)
    (hr : r 0 = 1) (ht : t 0 = 1) (hu : u 0 = 0) :
    HasDerivAt (fun s => Real.arctan (r s * u s / t s)) a 0 := by
  have h := (dr.mul du).div dt' (by rw [ht];norm_num)
  have m := (Real.hasDerivAt_arctan _).comp (0:ℝ) h
  simpa [Function.comp_def,hr,ht,hu] using! m

def detector (F : ℝ → ℝ → ℝ) (L b z : ℝ) :=
  deriv (tangent carrier (deriv (fun x => F x z) b)
    (-ClockBend.factor * ticks L z * deriv (fun x => dent x z) b)) 0

def reading (F : ℝ → ℝ → ℝ → ℝ) (L b : ℝ) :=
  b / mu * (detector (F L) L b (-L) - detector (F L) L b L)

theorem rayLimit {F : ℝ → ℝ → ℝ → ℝ} (h : ∀ L, Ray (F L) L) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun L => reading F L b) atTop (𝓝 coefficientIn) := by
  apply (flyby hb).congr
  intro L
  have e (z : ℝ) : detector (F L) L b z = angleSlope L b z := by
    have same : (fun x => F L x z) =ᶠ[𝓝 b] (fun x => wave L x z) := by
      filter_upwards [lt_mem_nhds hb] with x hx
      rw [determined (h L) (show 0 < x from hx)]
    unfold detector angleSlope
    rw [same.deriv_eq]
  rw [reading,e,e];rfl

/-- Inward-positive, clock-normalized. Conditional only on the stated
    ray model. This quantifies over all its solutions, and it has a solution. -/
theorem maxwellRay :
    BranchID.low BranchID.empty = Modes.phase ∧ Continuous BranchID.low ∧
    Low carrier ∧ (∀ L, Ray (wave L) L) ∧ coefficientIn < 0 ∧
    ∀ F, (∀ L, Ray (F L) L) → ∀ b, 0 < b →
      ¬ Tendsto (fun L => reading F L b) atTop (𝓝 4) := by
  refine ⟨BranchID.vacuum.1,BranchID.tracks.1,BranchID.populated.1,existsRay,sign,?_⟩
  intro F hf b hb four
  have e := tendsto_nhds_unique (rayLimit hf hb) four
  linarith only [e,sign]

/-- Full projected frozen symbol including affine link phase. Unlike
    spatial, this varies the site coefficients and the frequency as well. -/
def coupled (i : CubicSite) (y w p r s : ℝ) :=
  LeanMetric.shift alpha (-(y-s*w)) + (ratio y)^2 * beat i (y-s*w) s -
    (dt^2 * symbol (pivot+s*p) +
      (ModeIndex.first i s - 1 - 2 * ModeIndex.cross i s * ratio y + second i s * (ratio y)^2) *
        (dt^2 * symbol (pivot+s*p+s*r)))

theorem frozenBeta (i : CubicSite) : Matter.tuned i 0 = beta := by
  have hp : pop 0 i = Stage2.bath := by simp [pop,Stage2.population,Stage2.radius,Stage2.K]
  have v : Matter.load i 0 = χref^2 + Stage2.bath := by simp [Matter.load,rad,Stage2.radius,hp]
  have e := (Matter.rotorMatch i).self_of_nhds
  rw [v] at e
  rw [beta,Modes.base.2.2]
  exact e.symm

theorem mixedBeat {i : CubicSite} (hi : i ≠ 0) (y w : ℝ) :
    HasDerivAt (fun s => beat i (y-s*w) s)
      (deltaShift y * c19SliceKernel i + (-2*(beta*circle (-y)).im)*(-w)) 0 := by
  have x := ((hasDerivAt_id' (0:ℝ)).mul_const w).const_sub y
  have c := (Matter.turnSlope i hi).mul (x.cos.const_sub 1)
  have t := (Matter.pitchSlope i hi).mul x.sin
  have hr : Matter.turn i 0 = beta.re := congrArg Complex.re (frozenBeta i)
  have hs : Matter.pitch i 0 = beta.im := congrArg Complex.im (frozenBeta i)
  convert (c.sub t).const_mul 2 using 1
  · funext s; simp only [beat,LeanMetric.shift,Matter.tuned,Real.cos_neg,Real.sin_neg,Pi.sub_apply,Pi.mul_apply];ring
  · simp only [hr,hs,zero_mul,sub_zero,Complex.mul_im,circle,Real.sin_neg,Real.cos_neg]
    unfold deltaShift clockSlope Matter.dclock
    ring

theorem pitchRate (p : ℝ) : HasDerivAt (fun s : ℝ => dt^2 * symbol (pivot+s*p))
    (slopeK*p) 0 := by
  have d := ((hasDerivAt_id' (0:ℝ)).mul_const p).const_add pivot
  simp_rw [diagonal]
  convert (((d.cos.const_sub 1).const_mul 32).add
    (((d.const_mul 2).cos.const_sub 1).const_mul 4)).const_mul (dt^2) using 1
  simp only [zero_mul,add_zero]
  unfold slopeK;ring

theorem coupledRate {i : CubicSite} (hi : i ≠ 0) (y n q w p : ℝ) :
    HasDerivAt (coupled i y w p (-ClockBend.factor*n*q))
      (shellRate y (Matter.dclock i) n q w p) 0 := by
  let r := -ClockBend.factor*n*q
  have hh := derivativeRow alpha y
  have hx := ((hasDerivAt_id' (0:ℝ)).mul_const w).const_sub y
  have hz : HasDerivAt (fun x => LeanMetric.shift alpha (-x))
      (-2*(alpha*circle (-y)).im) (y-0*w) := by simpa using hh
  have u := (hz.comp 0 hx).add ((mixedBeat hi y w).const_mul ((ratio y)^2))
  obtain ⟨da,db,dm,_⟩ := rates hi y
  have g := (((da.sub_const 1).sub ((dm.const_mul 2).mul_const (ratio y))).add
    (db.mul_const ((ratio y)^2)))
  have v := (pitchRate p).add (g.mul (pitchRate (p+r)))
  obtain ⟨_,fa,fb,fm,_⟩ := ModeIndex.start i y
  have o : dt^2 * symbol pivot = t₀ := by rw [pivot,launchSymbol]
  have k : χref * Matter.dclock i = c19SliceKernel i := by
    unfold Matter.dclock;field_simp
  convert u.sub v using 1
  · funext s
    simp only [coupled,Pi.sub_apply,Pi.mul_apply,Pi.add_apply,Function.comp_apply,r]
    rw [mul_add s p,← add_assoc pivot]
  · simp only [Pi.add_apply,Pi.sub_apply,zero_mul,add_zero,fa,fb,fm,o,shellRate,k]
    unfold speedWeight ModeIndex.drive areaW stiffness r
    ring

theorem projectedLaw {i : CubicSite} (hi : i ≠ 0) (n q w p : ℝ) :
    deriv (coupled i carrier w p (-ClockBend.factor*n*q)) 0 = 0 ↔
    p + w / velocity carrier = localSlope carrier * Matter.dclock i + drag carrier*n*q := by
  rw [(coupledRate hi _ _ _ _ _).deriv,transport]

theorem coupledBase (i : CubicSite) (w p r : ℝ) :
    coupled i carrier w p r 0 = 0 := by
  obtain ⟨_,fa,fb,fm,fv⟩ := ModeIndex.start i carrier
  have o : dt^2 * symbol pivot = t₀ := by rw [pivot,launchSymbol]
  simp only [coupled,zero_mul,sub_zero,add_zero,fa,fb,fm,fv,o]
  have k := (carrierKernel 0).1
  unfold rowA rowB mix0 at k
  unfold PulseSpeed.a at k
  linear_combination k

/-- At a receiver the first-order angle remains the same when its two
    length scales or the longitudinal speed vary at first order. -/
theorem measured {r t : ℝ → ℝ} {k j : ℝ}
    (dr : HasDerivAt r k 0) (dt' : HasDerivAt t j 0) (hr : r 0 = 1) (ht : t 0 = 1)
    (F : ℝ → ℝ → ℝ) (L b z : ℝ) :
    let p := deriv (fun x => F x z) b
    let q := -ClockBend.factor * ticks L z * deriv (fun x => dent x z) b
    HasDerivAt (fun s => Real.arctan (r s * tangent carrier p q s / t s))
      (detector F L b z) 0 := by
  intro p q
  have d := (tilt carrier p q).differentiableAt.hasDerivAt
  exact ruler dr dt' d hr ht (by simp [tangent,side])

#print axioms maxwellRay
#print axioms calibrated
#print axioms fromFields
#print axioms ruler
#print axioms sideLaw
#print axioms linkLaw
#print axioms rayLimit
#print axioms projectedLaw
#print axioms coupledBase
#print axioms measured

end LightDeflection.MaxwellRay
