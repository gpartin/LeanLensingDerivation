import LightDeflection.SignalPlane
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

noncomputable section
namespace LightDeflection.PulseSpeed
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes

abbrev M := LeanMetric.mix radius0 pop0
abbrev A := m11 pop0
abbrev B := m22 radius0
abbrev a (y : ℝ) := LeanMetric.shift alpha (-y)
abbrev b (y : ℝ) := LeanMetric.shift beta (-y)
abbrev t₀ := dt^2*22
def D (t y : ℝ) := det alpha beta radius0 pop0 t (-y)
def High (y : ℝ) := Real.pi/2 < y ∧ y < Real.pi ∧
  t₀*A < a y ∧ t₀*B < b y ∧ D t₀ y = 0

theorem highExists : ∃ y, High y := by
  obtain ⟨ua,ub,ar,ai,br,bi,_⟩ := reference_rotors
  obtain ⟨t,d,e,h,c⟩ := bounds (L:=22) (by norm_num) (by norm_num)
  have low : beta.re < beta.im := by
    have r : beta.re < 3/5 := by
      have j := reference_data.2.2.2.2.2.2.1
      unfold beta rotor dt
      simp only
      linarith
    have u : beta.re*beta.re+beta.im*beta.im=1 := by
      simpa [Complex.mul_re] using congrArg Complex.re ub
    nlinarith
  let f (y : ℝ) := min (a y - t₀*A) (b y - t₀*B)
  have cf : Continuous f := by unfold f a b LeanMetric.shift; fun_prop
  have l : f (Real.pi/2) < 0 := by
    apply lt_of_le_of_lt (min_le_right _ _)
    have q : 0 < t₀*B := mul_pos t (by unfold B m22; have := reference_data.1; positivity)
    simp only [b,LeanMetric.shift,Real.sin_neg,Real.cos_neg,Real.sin_pi_div_two,Real.cos_pi_div_two]
    linarith
  have u : 1 < f Real.pi := by
    simp [f,a,b,t₀,A,B,LeanMetric.shift]
    constructor <;> linarith
  have cd : Continuous (D t₀) := by unfold D det LeanMetric.shift; fun_prop
  have top : 0 < D t₀ Real.pi := by
    obtain ⟨p,q⟩ := lt_min_iff.mp u
    change 0 < (a _ - t₀*A)*(b _ - t₀*B) - (t₀*M)^2
    have g : 1 < (a Real.pi - t₀*A)*(b Real.pi - t₀*B) :=
      one_lt_mul_of_lt_of_le p q.le
    change 0 < t₀*M at h
    change t₀*M < 1/2 at c
    nlinarith only [g,h,c]
  obtain ⟨m,⟨lm,mu⟩,fm⟩ := intermediate_value_Ioo (by linarith [Real.pi_pos] : Real.pi/2 ≤ Real.pi)
    cf.continuousOn (show (0:ℝ) ∈ Set.Ioo _ _ from ⟨l,by linarith only [u]⟩)
  have dn : D t₀ m < 0 := by
    change (a m - t₀*A)*(b m - t₀*B) - (t₀*M)^2 < 0
    change 0 < t₀*M at h
    unfold f at fm
    rcases min_choice (a m - t₀*A) (b m - t₀*B) with z|z <;>
      rw [z] at fm <;> rw [fm] <;> nlinarith only [sq_pos_of_pos h]
  obtain ⟨y,⟨my,yu⟩,dy⟩ := intermediate_value_Ioo mu.le cd.continuousOn
    (show (0:ℝ) ∈ Set.Ioo _ _ from ⟨dn,top⟩)
  have grow (z : ℂ) (r : 1/2 < z.re) (i : 0 < z.im) :
      LeanMetric.shift z (-m) < LeanMetric.shift z (-y) := by
    have j := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) yu.le my
    have k := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos] : -(Real.pi/2) ≤ Real.pi-y)
      (by linarith : Real.pi-m ≤ Real.pi/2) (by linarith)
    rw [Real.sin_pi_sub,Real.sin_pi_sub] at k
    simp only [LeanMetric.shift, Real.cos_neg, Real.sin_neg]
    linarith only [mul_lt_mul_of_pos_left j (show 0 < z.re by linarith),
      mul_lt_mul_of_pos_left k i]
  obtain ⟨p,q⟩ := le_min_iff.mp fm.ge
  exact ⟨y,lm.trans my,yu,(sub_nonneg.mp p).trans_lt (grow _ ar ai),
    (sub_nonneg.mp q).trans_lt (grow _ br bi),dy⟩

def P (y : ℝ) := a y * B + b y * A
def disc (y : ℝ) := P y ^ 2 - 4*B*(a y*b y)
def freq (y : ℝ) := (P y - Real.sqrt (disc y))/(2*B)
def cs (y : ℝ) := Real.sqrt (9 - freq y/dt^2/8) - 2
def pitch (y : ℝ) := Real.arccos (cs y)

theorem coeff : A * B - M^2 = B ∧ 0 < B ∧ 0 < A ∧ 0 < M := by
  obtain ⟨r,_,p,_⟩ := reference_data
  unfold A B M m11 m22 LeanMetric.mix
  exact ⟨by ring, by positivity, by positivity, by positivity⟩

theorem quad (t y : ℝ) : D t y = B*t^2-P y*t+a y*b y := by
  change (a y-t*A)*(b y-t*B)-(t*M)^2 = _
  unfold P
  linear_combination t^2*coeff.1

theorem branchBase {y : ℝ} (h : High y) : 0 < disc y ∧ freq y = t₀ := by
  obtain ⟨e,l,p,q⟩ := coeff
  obtain ⟨_,_,u,v,d⟩ := h
  rw [quad] at d
  have r : 0 < P y - 2*B*t₀ := by
    have n : 0 < t₀ := by unfold t₀ dt; norm_num
    unfold P
    linarith only [mul_lt_mul_of_pos_right u l,mul_lt_mul_of_pos_right v p,
      mul_pos n (sq_pos_of_pos q),congrArg (fun x => t₀*x) e]
  have g : disc y = (P y - 2*B*t₀)^2 := by
    unfold disc
    linear_combination -4*B*d
  refine ⟨g.symm ▸ sq_pos_of_pos r,?_⟩
  rw [freq,g,Real.sqrt_sq r.le]
  field_simp
  ring

theorem branchLaw {y : ℝ} (h : High y) :
    pitch y = Real.pi/3 ∧ DifferentiableAt ℝ pitch y ∧
    ∀ᶠ x in 𝓝 y, shell (symbol (pitch x)) (-x) := by
  obtain ⟨g,f⟩ := branchBase h
  have t : 9 - freq y/dt^2/8 = (5/2:ℝ)^2 := by rw [f]; norm_num [t₀,dt]
  have u : cs y = 1/2 := by rw [cs,t,Real.sqrt_sq (by norm_num)]; norm_num
  have F : DifferentiableAt ℝ freq y := by
    have d : DifferentiableAt ℝ disc y := by unfold disc P a b LeanMetric.shift; fun_prop
    have p : DifferentiableAt ℝ P y := by unfold P a b LeanMetric.shift; fun_prop
    exact (p.sub (d.sqrt g.ne')).div_const _
  have C : DifferentiableAt ℝ cs y :=
    ((((F.div_const _).div_const _).const_sub 9).sqrt (by rw [t]; norm_num)).sub_const _
  have k : pitch y = Real.pi/3 := by
    rw [pitch,u,← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  refine ⟨k,(Real.differentiableAt_arccos.mpr (by rw [u]; norm_num)).comp y C,?_⟩
  have d : Continuous disc := by unfold disc P a b LeanMetric.shift; fun_prop
  filter_upwards [d.continuousAt.eventually (lt_mem_nhds g),
    C.continuousAt.eventually (Ioo_mem_nhds (show -1 < cs y by linarith)
      (show cs y < 1 by linarith)),
    F.continuousAt.eventually (gt_mem_nhds (show freq y < 72*dt^2 by rw [f]; norm_num [t₀,dt]))]
    with x dg cx fx
  have sq := Real.sq_sqrt (show 0 ≤ 9 - freq x/dt^2/8 by
    norm_num [dt,div_eq_mul_inv] at fx ⊢; linarith only [fx])
  have p : dt^2*symbol (pitch x) = freq x := by
    rw [diagonal,Real.cos_two_mul,pitch,Real.cos_arccos cx.1.le cx.2.le]
    unfold cs dt
    unfold dt at sq
    linear_combination -8/361*sq
  change D (dt^2*symbol (pitch x)) x = 0
  rw [p,quad,freq]
  have l := coeff.2.1
  have w := Real.sq_sqrt (show 0 ≤ disc x from le_of_lt dg)
  field_simp
  unfold disc at w ⊢
  linear_combination w

theorem positiveDelay {y : ℝ} (h : High y) : 0 < deriv pitch y := by
  obtain ⟨k,f,r⟩ := branchLaw h
  obtain ⟨_,_,ar,ai,br,bi,_⟩ := reference_rotors
  obtain ⟨l,u,p,q,_⟩ := h
  have rowD (z : ℂ) (hr : 1/2 < z.re) (hi : 0 < z.im) :
      ∃ v : ℝ, 0 < v ∧ HasDerivAt (fun x => LeanMetric.shift z (-x)) v y := by
    have d := (hasDerivAt_id' y).neg
    refine ⟨_,?_,(((d.cos.const_sub 1).const_mul z.re).add (d.sin.const_mul z.im)).const_mul 2⟩
    have s := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) u
    have c := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ Real.pi/2) u.le l
    rw [Real.cos_pi_div_two] at c
    simp only [Pi.neg_apply,Real.sin_neg,Real.cos_neg]
    linarith only [mul_pos (show 0 < z.re by linarith) s, mul_neg_of_pos_of_neg hi c]
  obtain ⟨v,vp,vd⟩ := rowD _ ar ai
  obtain ⟨w,wp,wd⟩ := rowD _ br bi
  by_contra! no
  obtain ⟨d,hd,dd⟩ : ∃ d : ℝ, d ≤ 0 ∧ HasDerivAt (fun x => dt^2*symbol (pitch x)) d y := by
    simp_rw [diagonal]
    have s := f.hasDerivAt
    refine ⟨_,?_,(((s.cos.const_sub 1).const_mul 32).add
      (((s.const_mul 2).cos.const_sub 1).const_mul 4)).const_mul (dt^2)⟩
    rw [k]
    have j := Real.sin_pos_of_pos_of_lt_pi (by positivity : 0 < Real.pi/3) (by linarith [Real.pi_pos])
    have i := Real.sin_pos_of_pos_of_lt_pi (by positivity : 0 < 2*(Real.pi/3)) (by linarith [Real.pi_pos])
    apply mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    linarith only [mul_nonpos_of_nonneg_of_nonpos j.le no,mul_nonpos_of_nonneg_of_nonpos i.le no]
  have z := (((vd.sub (dd.mul_const A)).mul (wd.sub (dd.mul_const B))).sub
    ((dd.mul_const M).pow 2)).unique ((hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq r)
  simp only [Pi.sub_apply,k,launchSymbol,Nat.cast_ofNat] at z
  obtain ⟨_,hb,ha,hm⟩ := coeff
  have vv := sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg hd ha.le).trans_lt vp)
  have ww := sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg hd hb.le).trans_lt wp)
  change (v-d*A)*(b y-t₀*B)+(a y-t₀*A)*(w-d*B)-2*(t₀*M)^1*(d*M)=0 at z
  have tp : 0 < t₀ := by norm_num [t₀,dt]
  linarith only [z,mul_pos vv (sub_pos.mpr q),mul_pos (sub_pos.mpr p) ww,
    mul_nonpos_of_nonneg_of_nonpos (mul_pos tp hm).le (mul_nonpos_of_nonpos_of_nonneg hd hm.le)]

end LightDeflection.PulseSpeed
