import LightDeflection.SpeedGap
import LightDeflection.PulseInteractions
import LightDeflection.ClockBend
noncomputable section
namespace LightDeflection.ModeIndex
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic hiding ratio
open LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes hiding A B
open LightDeflection.PulseSpeed
open LightDeflection.MaxwellReuse
open LightDeflection.PulseComparison
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1600000

/- Fixed rotating frequency at the two forward modes. Freeze the local
   populated coefficients only. This is not a ray equation. -/
def deltaA : ℝ := 2*χref*Stage2.slope / 361
def deltaB : ℝ := -2*χref / 361
def deltaM : ℝ := (χref^2 * Stage2.slope - Stage2.bath) / (361 * pop0)
def clockSlope := Matter.H * Matter.g / χref
def deltaShift (y : ℝ) :=
  2*clockSlope*(1-Real.cos y + (Matter.C / Matter.S)*Real.sin y)
def drive (y : ℝ) :=
  (ratio y)^2 * deltaShift y -
    t₀ * (deltaA - 2 * deltaM * ratio y + deltaB * (ratio y)^2)

theorem materialBounds : 0.022 < deltaA ∧ deltaA < 0.023 ∧
    -0.084 < deltaB ∧ deltaB < -0.08 ∧ -0.001 < deltaM ∧ deltaM < 0 := by
  have p : 7 < pop0 := by nlinarith only [Modes.base.1,Stability.bathRange.1,reference_data.2.2.1]
  have d : -2 < χref^2 * Stage2.slope - Stage2.bath ∧
      χref^2 * Stage2.slope - Stage2.bath < 0 := by
    norm_num [Stage2.slope,Stage2.bath,Stage2.w]
  have v : 0 < 361 * pop0 := by linarith
  unfold deltaM
  refine ⟨?_,?_,?_,?_,(lt_div_iff₀ v).mpr (by linarith),div_neg_of_neg_of_pos d.2 v⟩ <;>
    norm_num [deltaA,deltaB,Stage2.slope]

theorem rotorBounds : 0 < clockSlope ∧ clockSlope < 0.031 ∧
    0 < Matter.C / Matter.S ∧ Matter.C / Matter.S < 0.8 := by
  have c : 0 < Matter.C ∧ Matter.C < 0.6 := by
    norm_num [Matter.C,Matter.H,Matter.M,Stage2.bath,Stage2.slope,Stage2.w]
  have v := Matter.positiveS
  have s : 0.8 < Matter.S := by nlinarith only [v,Matter.Ssq,Matter.rangeU.1]
  refine ⟨?_,?_,div_pos c.1 v,(div_lt_iff₀ v).mpr (by linarith)⟩ <;>
    norm_num [clockSlope,Matter.H,Matter.g,Stage2.slope]

/-- Sharpen BranchWeights.lowRatio using the actual nonzero second diagonal. -/
theorem smallMix {y : ℝ} (h : Low y) : ratio y < 0.1 := by
  have u : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo ⟨by linarith [h.1,Real.pi_pos],h.2.1⟩
  have v := Real.sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2.1,Real.pi_pos])
  have e := visibleNegative (L:=22) (by norm_num) (by norm_num) h.1 (by linarith [h.2.1,Real.pi_pos]) h.2.2
  have a := shiftPositive e
  simp only [LeanMetric.shift,Real.sin_neg,Real.cos_neg] at a
  have l : 0.36 * Real.sin y < 1-Real.cos y := by
    linarith only [a,mul_lt_mul_of_pos_right alphaBounds.2.2.1 v,
      mul_le_mul_of_nonneg_right (show alpha.re ≤ 1 by linarith [alphaBounds.2.1])
        (sub_nonneg.mpr (Real.cos_le_one y))]
  have k : 0.5 < Real.sin y := by
    by_contra! z
    have c : 0.8 < Real.cos y := by nlinarith [Real.sin_sq_add_cos_sq y]
    nlinarith only [Real.sin_sq_add_cos_sq y, mul_lt_mul_of_pos_right l
      (show 0 < 1+Real.cos y by linarith),mul_lt_mul_of_pos_left c v,
      mul_le_mul_of_nonneg_left z v.le]
  have p : 1-Real.cos y ≤ Real.sin y := by
    nlinarith [Real.sin_sq_add_cos_sq y,mul_pos u v]

  have t : 0.038 < t₀*PulseSpeed.B := by norm_num [t₀,dt,PulseSpeed.B,m22,radius0]
  have r : rowB y < -0.238 := by
    simp only [rowB,PulseSpeed.b,LeanMetric.shift,Real.sin_neg,Real.cos_neg]
    linarith only [t,mul_lt_mul_of_pos_right betaBounds.2 v,
      mul_le_mul_of_nonneg_right betaBounds.1.le (sub_nonneg.mpr (Real.cos_le_one y)),p,k]
  have m : mix0 < 0.023 := by
    have q : pop0 < 8.1 := by nlinarith only [Modes.base.1,Stability.bathRange.2]
    norm_num [mix0,t₀,dt,PulseSpeed.M,LeanMetric.mix,radius0]
    linarith
  linarith only [(rowIdentities h.2.2).2.1,m,mul_lt_mul_of_pos_left r (lowRatio h).1]

theorem fastSign {y : ℝ} (h : Low y) : drive y < 0 := by
  obtain ⟨a,_,b,_,_,m⟩ := materialBounds
  obtain ⟨q,r,c,v⟩ := rotorBounds
  have u : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo ⟨by linarith [h.1,Real.pi_pos],h.2.1⟩
  have f : 1 - Real.cos y + Matter.C / Matter.S * Real.sin y < 1.8 := by
    linarith only [v,u,mul_le_mul_of_nonneg_left (Real.sin_le_one y) c.le]
  have j : deltaShift y < 0.112 := by
    unfold deltaShift
    linarith only [r,mul_lt_mul_of_pos_left f q]
  have z := (lowRatio h).1
  have w : (ratio y)^2 < 0.01 := by nlinarith only [smallMix h,z]
  unfold drive t₀ dt
  linarith only [a,w,mul_neg_of_neg_of_pos m z,mul_lt_mul_of_pos_right b (sq_pos_of_pos z),
    mul_lt_mul_of_pos_right j (sq_pos_of_pos z)]

theorem slowSign {y : ℝ} (h : High y) : 0 < drive y := by
  obtain ⟨_,a,_,b,_,m⟩ := materialBounds
  obtain ⟨q,_,c,_⟩ := rotorBounds
  have v := Real.sin_pos_of_pos_of_lt_pi (by linarith [h.1,Real.pi_pos] : 0 < y) h.2.1
  have f : 0 < deltaShift y := by
    unfold deltaShift
    exact mul_pos (by positivity) (by linarith only [highCos h,mul_pos c v])
  have z := highRatio h
  have n : ratio y < 0 := by linarith
  have w : 1600 < (ratio y)^2 := by nlinarith only [z]
  unfold drive t₀ dt
  nlinarith only [a,w,mul_pos_of_neg_of_neg m n,mul_lt_mul_of_pos_right b (sq_pos_of_neg n),
    mul_pos (sq_pos_of_neg n) f,sq_nonneg (ratio y+1)]

def amp (i : CubicSite) (s : ℝ) := Real.sqrt (pop s i)
def first (i : CubicSite) (s : ℝ) := m11 (amp i s)
def second (i : CubicSite) (s : ℝ) := m22 (rad s i)
def cross (i : CubicSite) (s : ℝ) := LeanMetric.mix (rad s i) (amp i s)
def beat (i : CubicSite) (y s : ℝ) := LeanMetric.shift (Matter.tuned i s) (-y)

theorem start (i : CubicSite) (y : ℝ) :
    amp i 0 = pop0 ∧ first i 0 = PulseSpeed.A ∧ second i 0 = PulseSpeed.B ∧ cross i 0 = PulseSpeed.M ∧ beat i y 0 = b y := by
  have p : pop 0 i = Stage2.bath := by simp [pop,Stage2.population,Stage2.radius,Stage2.K]
  have e : amp i 0 = pop0 := by
    rw [amp,p,← Modes.base.1,Real.sqrt_sq reference_data.2.2.1.le]
  have t : Matter.tuned i 0 = beta := by
    have v : Matter.load i 0 = χref^2 + Stage2.bath := by simp [Matter.load,rad,Stage2.radius,p]
    have w := (Matter.rotorMatch i).self_of_nhds
    rw [v] at w
    rw [beta,Modes.base.2.2]
    exact w.symm
  have r : rad 0 i = radius0 := by simp [rad,Stage2.radius,radius0]
  exact ⟨e,by rw [first,e],by rw [second,r],by rw [cross,r,e],by rw [beat,t]⟩

theorem rates {i : CubicSite} (hi : i ≠ 0) (y : ℝ) :
    HasDerivAt (first i) (deltaA * c19SliceKernel i) 0 ∧
    HasDerivAt (second i) (deltaB * c19SliceKernel i) 0 ∧
    HasDerivAt (cross i) (deltaM * c19SliceKernel i) 0 ∧
    HasDerivAt (beat i y) (deltaShift y * c19SliceKernel i) 0 := by
  have u : HasDerivAt (fun s => pop s i) (P1 i) 0 :=
    (matterRate i hi).congr_of_eventuallyEq (normMatter i).symm
  have p : HasDerivAt (amp i) (P1 i / (2*pop0)) 0 := by
    have t := u.sqrt (Matter.popPositive i).self_of_nhds.ne'
    rw [show Real.sqrt (pop 0 i) = pop0 from (start i y).1] at t
    exact t
  have r : HasDerivAt (fun s => rad s i) (-c19SliceKernel i) 0 :=
    by simpa only [rad,Stage2.radius,one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const (c19SliceKernel i)).const_sub χref
  have w := (start i y).1
  have z := reference_data.2.2.1
  refine ⟨?_,?_,?_,?_⟩
  · convert (((p.pow 2).div_const 361).const_add 1) using 1
    · rfl
    · rw [w];unfold P1 deltaA;field_simp;ring
  · convert ((r.pow 2).div_const 361) using 1
    · rfl
    · simp [rad,Stage2.radius,deltaB];ring
  · convert ((p.mul r).div_const 361) using 1
    · rfl
    · rw [w,deltaM,← Modes.base.1]
      simp only [P1,rad,Stage2.radius,zero_mul,sub_zero]
      field_simp
      ring
  · have t := Matter.turnSlope i hi
    have q := Matter.pitchSlope i hi
    convert (((t.mul_const (1-Real.cos y)).sub (q.mul_const (Real.sin y))).const_mul 2) using 1
    · funext s; simp [beat,LeanMetric.shift,Matter.tuned,sub_eq_add_neg]
    · unfold deltaShift clockSlope Matter.dclock;ring

/-- Use the actual off-pole source data as coefficients in the uniform
    transverse symbol. The surrounding sites are not replaced in the history. -/
def localDet (i : CubicSite) (y s t : ℝ) :=
  det alpha (Matter.tuned i s) (rad s i) (amp i s) t (-y)

def lin (i : CubicSite) (y s : ℝ) := a y * second i s + beat i y s * first i s
def discAt (i : CubicSite) (y s : ℝ) :=
  lin i y s ^ 2 - 4*second i s*(a y * beat i y s)
def root (i : CubicSite) (y sign s : ℝ) :=
  (lin i y s + sign * Real.sqrt (discAt i y s)) / (2 * second i s)
def cosine (i : CubicSite) (y sign s : ℝ) :=
  Real.sqrt (9 - root i y sign s / dt^2 / 8) - 2
def waveNumber (i : CubicSite) (y sign s : ℝ) := Real.arccos (cosine i y sign s)

def Forward (y sign : ℝ) := (Low y ∧ sign = 1) ∨ (High y ∧ sign = -1)

theorem baseRoot (i : CubicSite) {y sign : ℝ} (h : Forward y sign) :
    0 < discAt i y 0 ∧ root i y sign 0 = t₀ ∧ sign^2 = 1 ∧ D t₀ y = 0 := by
  obtain ⟨_,f,g,_,r⟩ := start i y
  have l : lin i y 0 = P y := by rw [lin,f,g,r];rfl
  have d : discAt i y 0 = disc y := by rw [discAt,l,g,r];rfl
  rw [root,l,d,g]
  rcases h with ⟨q,rfl⟩|⟨q,rfl⟩
  · rw [one_mul]
    exact ⟨(plusBase q).1,(plusBase q).2,by norm_num,q.2.2⟩
  · rw [neg_one_mul,← sub_eq_add_neg]
    exact ⟨(branchBase q).1,(branchBase q).2,by norm_num,q.2.2.2.2⟩

theorem quadratic (i : CubicSite) (y s t : ℝ) :
    localDet i y s t = second i s*t^2 - lin i y s*t + a y*beat i y s := by
  change (a y - t * first i s) * (beat i y s - t * second i s) - (t * cross i s)^2 = _
  unfold lin first second cross m11 m22 LeanMetric.mix
  ring

theorem localBranch {i : CubicSite} (hi : i ≠ 0) {y sign : ℝ} (h : Forward y sign) :
    waveNumber i y sign 0 = Real.pi/3 ∧ DifferentiableAt ℝ (waveNumber i y sign) 0 ∧
    ∀ᶠ s in 𝓝 (0:ℝ), localDet i y s (dt^2 * symbol (waveNumber i y sign s)) = 0 := by
  obtain ⟨d,r,e,_⟩ := baseRoot i h
  obtain ⟨f,g,_,b'⟩ := rates hi y
  have u : 0 < second i 0 := by rw [(start i y).2.2.1];exact PulseSpeed.coeff.2.1
  have l : DifferentiableAt ℝ (lin i y) 0 :=
    (g.differentiableAt.const_mul _).add (b'.differentiableAt.mul f.differentiableAt)
  have v : DifferentiableAt ℝ (discAt i y) 0 :=
    (l.pow 2).sub ((g.differentiableAt.const_mul _).mul (b'.differentiableAt.const_mul _))
  have z : DifferentiableAt ℝ (root i y sign) 0 :=
    (l.add ((v.sqrt d.ne').const_mul _)).div (g.differentiableAt.const_mul _) (by dsimp; positivity)
  have t : 9 - root i y sign 0/dt^2/8 = (5/2:ℝ)^2 := by rw [r]; norm_num [t₀,dt]
  have c : cosine i y sign 0 = 1/2 := by rw [cosine,t,Real.sqrt_sq (by norm_num)];norm_num
  have w : DifferentiableAt ℝ (cosine i y sign) 0 :=
    ((((z.div_const _).div_const _).const_sub 9).sqrt (by rw [t];norm_num)).sub_const _
  have k : waveNumber i y sign 0 = Real.pi/3 := by
    rw [waveNumber,c,← Real.cos_pi_div_three,Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  refine ⟨k,(Real.differentiableAt_arccos.mpr (by rw [c];norm_num)).comp 0 w,?_⟩
  filter_upwards [v.continuousAt.eventually (lt_mem_nhds d),
    g.continuousAt.eventually (lt_mem_nhds u),
    w.continuousAt.eventually (Ioo_mem_nhds (show -1 < cosine i y sign 0 by linarith)
      (show cosine i y sign 0 < 1 by linarith)),
    z.continuousAt.eventually (gt_mem_nhds (show root i y sign 0 < 72*dt^2 by
      rw [r];norm_num [dt,t₀]))] with s ds gs cs rs
  have sq := Real.sq_sqrt (show 0 ≤ 9 - root i y sign s/dt^2/8 by
    norm_num [dt,div_eq_mul_inv] at rs ⊢;linarith only [rs])
  have p : dt^2 * symbol (waveNumber i y sign s) = root i y sign s := by
    rw [diagonal,Real.cos_two_mul,waveNumber,Real.cos_arccos cs.1.le cs.2.le]
    unfold cosine dt
    unfold dt at sq
    linear_combination -8/361*sq
  rw [p,quadratic,root]
  have sqd : (sign * Real.sqrt (discAt i y s))^2 = discAt i y s := by
    rw [mul_pow,e,one_mul,Real.sq_sqrt ds.le]
  generalize sign * Real.sqrt (discAt i y s) = m at sqd ⊢
  rw [discAt] at sqd
  field_simp
  linarith only [sqd]

def indexRate (y : ℝ) := drive y / (slopeK * PulseComparison.stiffness y)

theorem waveSlope {i : CubicSite} (hi : i ≠ 0) {y sign : ℝ} (h : Forward y sign) :
    HasDerivAt (waveNumber i y sign) (indexRate y * c19SliceKernel i) 0 := by
  obtain ⟨key,f,r⟩ := localBranch hi h
  obtain ⟨da,db,dm,dv⟩ := rates hi y
  let k := waveNumber i y sign
  let t := fun s => dt^2 * symbol (k s)
  have dk := f.hasDerivAt
  have dt' : HasDerivAt t (slopeK * deriv k 0) 0 := by
    unfold t
    simp_rw [diagonal]
    convert (((dk.cos.const_sub 1).const_mul 32).add
      (((dk.const_mul 2).cos.const_sub 1).const_mul 4)).const_mul (dt^2) using 1
    rw [key]
    unfold slopeK pivot k
    ring
  have t0 : t 0 = t₀ := by unfold t k;rw [key,launchSymbol]
  have eq := (((dt'.mul da).const_sub (a y) |>.mul (dv.sub (dt'.mul db))).sub
    ((dt'.mul dm).pow 2)).unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq r)
  obtain ⟨_,fa,fb,fm,fv⟩ := start i y
  simp only [Pi.sub_apply,Pi.mul_apply,t0,fa,fb,fm,fv] at eq
  obtain ⟨nz,m,g⟩ := rowIdentities (baseRoot i h).2.2.2
  let u := slopeK * deriv k 0
  change -(u*PulseSpeed.A + t₀*(deltaA*c19SliceKernel i)) * rowB y +
      rowA y * (deltaShift y*c19SliceKernel i - (u*PulseSpeed.B + t₀*(deltaB*c19SliceKernel i))) -
      2*mix0^1*(u*PulseSpeed.M + t₀*(deltaM*c19SliceKernel i)) = 0 at eq
  rw [m,g] at eq
  have op : drive y * c19SliceKernel i = u * PulseComparison.stiffness y := by
    apply mul_right_cancel₀ nz
    unfold drive PulseComparison.stiffness
    linear_combination eq
  have pos : 0 < slopeK * PulseComparison.stiffness y :=
    mul_pos (by linarith [slopeBounds.1]) (by linarith [stiff y])
  have z : deriv k 0 = indexRate y * c19SliceKernel i := by
    rw [indexRate,div_mul_eq_mul_div,eq_div_iff pos.ne',op]
    unfold u;ring
  exact z ▸ (show HasDerivAt k (deriv k 0) 0 from dk)

/-- Phase speed in depth labels per update in the rotating frame. -/
def phaseSpeed (i : CubicSite) (y sign s : ℝ) := y / waveNumber i y sign s

theorem phaseRate {i : CubicSite} (hi : i ≠ 0) {y sign : ℝ} (h : Forward y sign) :
    HasDerivAt (phaseSpeed i y sign)
      ((-y * indexRate y / (Real.pi/3)^2) * c19SliceKernel i) 0 := by
  have q := (localBranch hi h).1
  have v := (hasDerivAt_const (0:ℝ) y).div (waveSlope hi h) (by rw [q];positivity)
  convert v using 1
  · rfl
  · rw [q];ring

theorem signs {x y : ℝ} (l : Low x) (h : High y) : indexRate x < 0 ∧ 0 < indexRate y := by
  have p (z : ℝ) : 0 < slopeK * PulseComparison.stiffness z :=
    mul_pos (by linarith [slopeBounds.1]) (by linarith [stiff z])
  exact ⟨div_neg_of_neg_of_pos (fastSign l) (p x),div_pos (slowSign h) (p y)⟩

theorem outside {B : ℤ} (hb : 0 < B) {i : CubicSite} (side : lateral i < B) :
    mirror B i ≠ 0 := by
  intro e
  have r : lateral (mirror B i) = 2*B-lateral i := by simp [lateral,mirror];ring
  rw [e,show lateral 0 = 0 by rfl] at r
  omega

/-- Signed comparison between the nearer and farther member of each
    off-pole pair. Neither branch was chosen by its deflection sign. -/
theorem opposite {x y : ℝ} (l : Low x) (h : High y) {B : ℤ} (hb : 0 < B)
    {i : CubicSite} (hi : i ≠ 0) (side : lateral i < B) :
    deriv (phaseSpeed (mirror B i) x 1) 0 < deriv (phaseSpeed i x 1) 0 ∧
    deriv (phaseSpeed i y (-1)) 0 < deriv (phaseSpeed (mirror B i) y (-1)) 0 := by
  have f : Forward x 1 := Or.inl ⟨l,rfl⟩
  have g : Forward y (-1) := Or.inr ⟨h,rfl⟩
  have u := outside hb side
  have b := greenOrder hb i side
  have e : 0 < y := by linarith [h.1,Real.pi_pos]
  obtain ⟨m,n⟩ := signs l h
  rw [(phaseRate hi f).deriv,(phaseRate hi g).deriv,(phaseRate u f).deriv,(phaseRate u g).deriv]
  exact ⟨mul_lt_mul_of_pos_left b (div_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos l.1) m) (by positivity)),
    mul_lt_mul_of_neg_left b (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos e) n)
      (by positivity))⟩

/-- Local wavenumber contrasts have one sign at every depth of the source
    strip, but opposite signs for the two forward modes. This adds the
    local phases only. It is not an assertion about transmitted energy. -/
def strip (m : ℤ) (Z : Finset ℤ) (y sign s : ℝ) :=
  ∑ z ∈ Z, (waveNumber (ClockBend.point m z) y sign s -
    waveNumber (ClockBend.point (m+1) z) y sign s)

def strength (m : ℤ) (Z : Finset ℤ) :=
  ∑ z ∈ Z, greenDiff (2*m+1) (ClockBend.point m z)

theorem stripRate {m : ℤ} (hm : 0 < m) (Z : Finset ℤ) {y sign : ℝ} (h : Forward y sign) :
    HasDerivAt (strip m Z y sign) (indexRate y * strength m Z) 0 := by
  have away (l z : ℤ) (hl : 0 < l) : ClockBend.point l z ≠ 0 := by
    intro e
    have u := congrArg lateral e
    simp [lateral,ClockBend.point] at u
    omega
  rw [strength,Finset.mul_sum]
  unfold strip
  apply HasDerivAt.fun_sum
  intro z _
  rw [greenDiff,ClockBend.swap,mul_sub]
  exact (waveSlope (away m z hm) h).sub (waveSlope (away (m+1) z (by omega)) h)

theorem splitStrip {m : ℤ} (hm : 0 < m) {Z : Finset ℤ} (ne : Z.Nonempty)
    {x y : ℝ} (l : Low x) (h : High y) :
    deriv (strip m Z x 1) 0 < 0 ∧ 0 < deriv (strip m Z y (-1)) 0 := by
  have g : 0 < strength m Z := by
    apply Finset.sum_pos _ ne
    intro z _
    exact sub_pos.mpr (greenOrder (show 0 < 2*m+1 by omega) (ClockBend.point m z)
      (by simp [lateral,ClockBend.point]; omega))
  rw [(stripRate hm Z (show Forward x 1 from Or.inl ⟨l,rfl⟩)).deriv,
    (stripRate hm Z (show Forward y (-1) from Or.inr ⟨h,rfl⟩)).deriv]
  exact ⟨mul_neg_of_neg_of_pos (signs l h).1 g,mul_pos (signs l h).2 g⟩

theorem twoModes {m : ℤ} (hm : 0 < m) {Z : Finset ℤ} (ne : Z.Nonempty) :
    ∃ x y : ℝ, Low x ∧ High y ∧ 0 < velocity y ∧ 2 * velocity y < velocity x ∧
      deriv (strip m Z x 1) 0 < 0 ∧ 0 < deriv (strip m Z y (-1)) 0 := by
  obtain ⟨x,l⟩ := lowExists
  obtain ⟨y,h⟩ := highExists
  have e := twiceAsFast l h
  rw [(lowSpeed l).2,(highSpeed h).2] at e
  exact ⟨x,y,l,h,(highSpeed h).2 ▸ inv_pos.mpr (highSpeed h).1,e,splitStrip hm ne l h⟩

/-- Local group velocity. Differentiate the two-field dispersion relation
    at fixed material coefficients, allowing the frequency to vary. -/
def fluxNum (i : CubicSite) (s k y : ℝ) :=
  let t := dt^2 * symbol k
  (dt^2 * (32*Real.sin k + 8*Real.sin (2*k))) *
    (first i s * (beat i y s - t*second i s) +
     second i s * (a y - t*first i s) + 2*(t*cross i s)*cross i s)

def fluxDen (i : CubicSite) (s k y : ℝ) :=
  let t := dt^2 * symbol k
  (-2 * (alpha * circle (-y)).im) * (beat i y s - t*second i s) +
  (-2 * (Matter.tuned i s * circle (-y)).im) * (a y - t*first i s)

def speed (i : CubicSite) (s k y : ℝ) := fluxNum i s k y / fluxDen i s k y

theorem groupLaw {i : CubicSite} {s y : ℝ} {k : ℝ → ℝ}
    (f : DifferentiableAt ℝ k y)
    (r : ∀ᶠ x in 𝓝 y, localDet i x s (dt^2 * symbol (k x)) = 0)
    (p : fluxDen i s (k y) y ≠ 0) :
    (deriv k y)⁻¹ = speed i s (k y) y := by
  let t := fun x => dt^2 * symbol (k x)
  let slope := dt^2 * (32*Real.sin (k y) + 8*Real.sin (2*k y))
  have d : HasDerivAt t (slope * deriv k y) y := by
    unfold t
    simp_rw [diagonal]
    have u := f.hasDerivAt
    convert (((u.cos.const_sub 1).const_mul 32).add
      (((u.const_mul 2).cos.const_sub 1).const_mul 4)).const_mul (dt^2) using 1
    unfold slope
    ring
  have v := derivativeRow alpha y
  have w := derivativeRow (Matter.tuned i s) y
  have eq := (((v.sub (d.mul_const (first i s))).mul (w.sub (d.mul_const (second i s)))).sub
    ((d.mul_const (cross i s)).pow 2)).unique ((hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq r)
  have z : fluxDen i s (k y) y = fluxNum i s (k y) y * deriv k y := by
    simp only [Pi.sub_apply] at eq
    simp only [fluxDen,fluxNum,a,beat]
    unfold slope t at eq
    linear_combination eq
  have ne : deriv k y ≠ 0 := right_ne_zero_of_mul (z ▸ p : fluxNum i s (k y) y * deriv k y ≠ 0)
  rw [speed,eq_div_iff p,z,mul_left_comm,inv_mul_cancel₀ ne,mul_one]

theorem atControl (i : CubicSite) {y sign : ℝ} (h : Forward y sign) :
    fluxDen i 0 (Real.pi/3) y ≠ 0 ∧ speed i 0 (Real.pi/3) y = velocity y := by
  obtain ⟨_,f,g,m,q⟩ := start i y
  have t : Matter.tuned i 0 = beta := by
    have v : Matter.load i 0 = χref^2 + Stage2.bath := by
      simp [Matter.load,rad,Stage2.radius,pop,Stage2.population,Stage2.K]
    have w := (Matter.rotorMatch i).self_of_nhds
    rw [v] at w
    rw [beta,Modes.base.2.2]
    exact w.symm
  obtain ⟨n,b',a'⟩ := rowIdentities (baseRoot i h).2.2.2
  have j : speedWeight y < 0 := by
    rcases h with ⟨l,_⟩|⟨l,_⟩
    · exact (smallWeight l).2
    · linarith [largeWeight l]
  have d : fluxDen i 0 (Real.pi/3) y = -2 * speedWeight y * rowB y := by
    simp only [fluxDen,t,f,g,q,launchSymbol]
    change _ * rowB y + _ * rowA y = _
    rw [a',speedWeight]
    ring
  have v : fluxNum i 0 (Real.pi/3) y = slopeK * PulseComparison.stiffness y * rowB y := by
    simp only [fluxNum,f,g,q,m,launchSymbol]
    change slopeK * (PulseSpeed.A * rowB y + PulseSpeed.B * rowA y + 2*mix0*PulseSpeed.M) = _
    rw [a',b',PulseComparison.stiffness]
    ring
  rw [speed,d,v,velocity]
  exact ⟨mul_ne_zero (by linarith) n,mul_div_mul_right _ _ n⟩

/-- For fixed material parameters near the reference, the wavenumber is a
    differentiable local function of frequency and solves the dispersion law. -/
theorem frequencyBranch (i : CubicSite) (s y sign : ℝ) (e : sign^2 = 1)
    (d : 0 < discAt i y s) (u : 0 < second i s) (pos : 0 < root i y sign s)
    (small : root i y sign s < 64*dt^2) :
    DifferentiableAt ℝ (fun x => waveNumber i x sign s) y ∧
    ∀ᶠ x in 𝓝 y, localDet i x s (dt^2 * symbol (waveNumber i x sign s)) = 0 := by
  have v : DifferentiableAt ℝ (fun x => discAt i x s) y := by
    unfold discAt lin beat a LeanMetric.shift;fun_prop
  have l : DifferentiableAt ℝ (fun x => lin i x s) y := by
    unfold lin beat a LeanMetric.shift;fun_prop
  have z : DifferentiableAt ℝ (fun x => root i x sign s) y :=
    (l.add ((v.sqrt d.ne').const_mul sign)).div_const _
  have q : 1 < 9 - root i y sign s / dt^2 / 8 ∧ 9 - root i y sign s / dt^2 / 8 < 9 := by
    norm_num [dt,div_eq_mul_inv] at small ⊢;constructor <;> linarith
  have p : 0 < 9 - root i y sign s / dt^2 / 8 := by linarith
  have c : -1 < cosine i y sign s ∧ cosine i y sign s < 1 := by
    have b := Real.sq_sqrt p.le
    have h := Real.sqrt_nonneg (9 - root i y sign s / dt^2 / 8)
    unfold cosine
    constructor <;> nlinarith only [b,h,q.1,q.2]
  have w : DifferentiableAt ℝ (fun x => cosine i x sign s) y :=
    ((((z.div_const _).div_const _).const_sub 9).sqrt p.ne').sub_const _
  refine ⟨(Real.differentiableAt_arccos.mpr (by constructor <;> linarith [c.1,c.2])).comp y w,?_⟩
  filter_upwards [v.continuousAt.eventually (lt_mem_nhds d),
      w.continuousAt.eventually (Ioo_mem_nhds c.1 c.2),
      z.continuousAt.eventually (gt_mem_nhds small)] with x dx cx rx
  have sq := Real.sq_sqrt (show 0 ≤ 9 - root i x sign s/dt^2/8 by
    norm_num [dt,div_eq_mul_inv] at rx ⊢;linarith only [rx])
  have k : dt^2 * symbol (waveNumber i x sign s) = root i x sign s := by
    rw [diagonal,Real.cos_two_mul,waveNumber,Real.cos_arccos cx.1.le cx.2.le]
    unfold cosine dt
    unfold dt at sq
    linear_combination -8/361*sq
  rw [k,quadratic,root]
  have sqd : (sign * Real.sqrt (discAt i x s))^2 = discAt i x s := by
    rw [mul_pow,e,one_mul,Real.sq_sqrt dx.le]
  generalize sign * Real.sqrt (discAt i x s) = m at sqd ⊢
  rw [discAt] at sqd
  field_simp
  linarith only [sqd]

theorem groupAtSource {i : CubicSite} (hi : i ≠ 0) {y sign : ℝ} (h : Forward y sign) :
    ∀ᶠ s in 𝓝 (0:ℝ), (deriv (fun x => waveNumber i x sign s) y)⁻¹ =
      speed i s (waveNumber i y sign s) y := by
  obtain ⟨d,r,e,_⟩ := baseRoot i h
  obtain ⟨f,g,_,b'⟩ := rates hi y
  have u : 0 < second i 0 := by rw [(start i y).2.2.1];exact PulseSpeed.coeff.2.1
  have l : DifferentiableAt ℝ (lin i y) 0 :=
    (g.differentiableAt.const_mul _).add (b'.differentiableAt.mul f.differentiableAt)
  have v : DifferentiableAt ℝ (discAt i y) 0 :=
    (l.pow 2).sub ((g.differentiableAt.const_mul _).mul (b'.differentiableAt.const_mul _))
  have z : DifferentiableAt ℝ (root i y sign) 0 :=
    (l.add ((v.sqrt d.ne').const_mul _)).div (g.differentiableAt.const_mul _) (by dsimp;positivity)
  have fk := (localBranch hi h).2.1.continuousAt
  have ft := (Matter.spinSlope hi).continuousAt
  have fc := f.continuousAt
  have gc := g.continuousAt
  have bc := b'.continuousAt
  have q : ContinuousAt (fun s => fluxDen i s (waveNumber i y sign s) y) 0 := by
    simp only [fluxDen,diagonal,Complex.mul_im]
    fun_prop
  have ne : fluxDen i 0 (waveNumber i y sign 0) y ≠ 0 := by
    rw [(localBranch hi h).1];exact (atControl i h).1
  filter_upwards [v.continuousAt.eventually (lt_mem_nhds d),gc.eventually (lt_mem_nhds u),
      z.continuousAt.eventually (lt_mem_nhds (show 0 < root i y sign 0 by rw [r];norm_num [t₀,dt])),
      z.continuousAt.eventually (gt_mem_nhds (show root i y sign 0 < 64*dt^2 by rw [r];norm_num [t₀,dt])),
      q.eventually_ne ne] with s ds gs ps rs ns
  obtain ⟨fd,eq⟩ := frequencyBranch i s y sign e ds gs ps rs
  exact groupLaw fd eq ns

/-- The two sites in the strip share an actual C19 edge. -/
theorem link (m z : ℤ) :
    nb (ClockBend.point m z) 16 = ClockBend.point (m+1) z := by
  funext k;fin_cases k <;> norm_num [ClockBend.point,stepAt,c19Coord] <;> ring

/-- The relative phase factor from LeanMetric.relative on an area bond.
    The common chi rotation cancels. -/
def rotation (i j : CubicSite) (n : ℕ) (s : ℝ) :=
  (star (Matter.tuned i s) * Matter.tuned j s)^n

theorem bondFactor (i j : CubicSite) (n : ℕ) (s : ℝ) :
    star ((alpha * Matter.tuned i s)^n) * (alpha * Matter.tuned j s)^n =
    rotation i j n s := by
  rw [rotation,star_pow,← mul_pow,star_mul]
  congr 1
  calc
    _ = star (Matter.tuned i s) * (star alpha * alpha) * Matter.tuned j s := by ring
    _ = _ := by rw [show star alpha * alpha = 1 from reference_rotors.1,mul_one]

theorem relativeRate {i j : CubicSite} (hi : i ≠ 0) (hj : j ≠ 0) (n : ℕ) :
    HasDerivAt (rotation i j n)
      ((n:ℂ) * ↑(ChargeReversal.spin j - ChargeReversal.spin i) * Complex.I) 0 := by
  have k : star Matter.spin * Matter.spin = 1 := by
    apply Complex.ext <;> simp [Matter.spin,Complex.mul_re,Complex.mul_im]
    all_goals first | ring1 | nlinarith only [Matter.sinLaw,Matter.Ssq]
  have factor (l : CubicSite) : Matter.spinRate * ↑(c19SliceKernel l) =
      Matter.spin * (↑(ChargeReversal.spin l) * Complex.I) := by
    have v := Matter.positiveS.ne'
    unfold Matter.spinRate Matter.spin ChargeReversal.spin Matter.dclock
    push_cast
    have nz : (Matter.S:ℂ) ≠ 0 := by exact_mod_cast v
    field_simp
    ring_nf
    simp [Complex.I_sq]
  have z : star (Matter.spinRate * ↑(c19SliceKernel i)) * Matter.spin +
      star Matter.spin * (Matter.spinRate * ↑(c19SliceKernel j)) =
      ↑(ChargeReversal.spin j - ChargeReversal.spin i) * Complex.I := by
    rw [factor,factor,star_mul,star_mul,show star Complex.I = -Complex.I from Complex.conj_I,
      show star (ChargeReversal.spin i:ℂ) = ↑(ChargeReversal.spin i) from Complex.conj_ofReal _,
      Complex.ofReal_sub]
    linear_combination ((ChargeReversal.spin j:ℂ) - ↑(ChargeReversal.spin i)) * Complex.I * k
  have d := ((Matter.spinSlope hi).star.fun_mul (Matter.spinSlope hj)).pow n
  simp only [Matter.spinZero,k,one_pow,mul_one,z] at d
  rw [← mul_assoc] at d
  exact d

/-- The uniform-symbol substitution drops a term of first order in source
    strength, even on a link arbitrarily far upstream or downstream. -/
theorem mismatch {m : ℤ} (hm : 0 < m) (z : ℤ) {n : ℕ} (hn : 0 < n) :
    0 < (deriv (rotation (ClockBend.point m z) (nb (ClockBend.point m z) 16) n) 0).im := by
  have away (l : ℤ) (hl : 0 < l) : ClockBend.point l z ≠ 0 := by
    intro e
    have u := congrArg lateral e
    simp [lateral,ClockBend.point] at u
    omega
  rw [link,(relativeRate (away m hm) (away (m+1) (by omega)) n).deriv]
  simpa [Complex.mul_im,Complex.mul_re] using
    mul_pos (show (0:ℝ) < n by exact_mod_cast hn) (sub_pos.mpr (ClockBend.stripSign hm z))

/-- The omitted relative rotation and the retained local wavenumber signal
    have exactly the same Green contrast. This statement is about coefficients,
    before contraction with a wave and before any cancellation in the flux. -/
theorem sameScale {m : ℤ} (hm : 0 < m) (z : ℤ) (n : ℕ) :
    (deriv (rotation (ClockBend.point m z) (nb (ClockBend.point m z) 16) n) 0).im =
      (n:ℝ) * (ClockBend.factor / χref) *
      greenDiff (2*m+1) (ClockBend.point m z) := by
  have away (l : ℤ) (hl : 0 < l) : ClockBend.point l z ≠ 0 := by
    intro e
    have u := congrArg lateral e
    simp [lateral,ClockBend.point] at u
    omega
  rw [link,(relativeRate (away m hm) (away (m+1) (by omega)) n).deriv,
    greenDiff,ClockBend.swap,ClockBend.spinLaw,ClockBend.spinLaw]
  simp only [Complex.mul_im,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.natCast_re,Complex.natCast_im,Matter.dclock]
  ring

theorem stripComparison {m : ℤ} (hm : 0 < m) (Z : Finset ℤ) (n : ℕ)
    {y sign : ℝ} (h : Forward y sign) :
    indexRate y * (∑ z ∈ Z,
      (deriv (rotation (ClockBend.point m z) (nb (ClockBend.point m z) 16) n) 0).im) =
    (n:ℝ) * (ClockBend.factor / χref) * deriv (strip m Z y sign) 0 := by
  simp only [sameScale hm,(stripRate hm Z h).deriv,strength,← Finset.mul_sum]
  ring

end LightDeflection.ModeIndex

