import Checks.ModeTarget
noncomputable section
namespace LightDeflection.PitchScan
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic hiding ratio
open LightDeflection.Dynamic.Flyby
open LightDeflection.MaxwellReuse LightDeflection.PulseComparison
open LightDeflection.PulseSpeed
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1800000

def t (k : ℝ) := dt^2 * Modes.symbol k
def u (k y : ℝ) := a y - t k * PulseSpeed.A
def v (k y : ℝ) := b y - t k * B
def j (k : ℝ) := t k * M
def detK (k y : ℝ) := u k y * v k y - j k ^ 2
def band := Set.Ioc (0:ℝ) Real.pi
variable {k : ℝ}

theorem scale (hk : k ∈ band) : 0 < t k ∧ t k < 0.178 := by
  have e := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hk.2 hk.1
  rw [Real.cos_zero] at e
  rw [t,Modes.diagonal,Real.cos_two_mul,dt]
  constructor <;> nlinarith only [e,Real.neg_one_le_cos k,sq_nonneg (Real.cos k+1)]

theorem constants : 1 < PulseSpeed.A ∧ PulseSpeed.A < 1.18 ∧ 0.63 < B ∧ B < 0.64 ∧ 0 < M ∧ M < 0.34 := by
  have p := reference_data.2.2.1
  have q := reference_data.2.2.2.1
  unfold PulseSpeed.A B M m11 m22 LeanMetric.mix radius0
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> nlinarith

theorem sep (hk : k ∈ band) :
    (∀ y ∈ Set.Icc (0:ℝ) (Real.pi/2), v k y < 0) ∧
    0 < detK k 0 ∧ detK k (Real.pi/2) < 0 := by
  obtain ⟨l,h⟩ := scale hk
  obtain ⟨_,x,q,_,_,_⟩ := constants
  have n (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) (Real.pi/2)) : v k y < 0 := by
    have s := Real.sin_nonneg_of_nonneg_of_le_pi hy.1 (show y ≤ Real.pi by linarith [hy.2,Real.pi_pos])
    have c := Real.cos_nonneg_of_mem_Icc (show y ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
      ⟨by linarith [hy.1,Real.pi_pos],hy.2⟩)
    have w : 1-Real.cos y ≤ Real.sin y := by nlinarith only [s,c,Real.sin_sq_add_cos_sq y,mul_nonneg s c]
    simp only [v,b,LeanMetric.shift,Real.cos_neg,Real.sin_neg]
    linarith only [mul_pos l (by linarith : 0 < B),s,w,
      mul_le_mul_of_nonneg_right betaBounds.1.le (sub_nonneg.mpr (Real.cos_le_one y)),
      mul_le_mul_of_nonneg_right betaBounds.2.le s]
  have z : 0 < u k (Real.pi/2) := by
    simp [u,a,LeanMetric.shift]
    nlinarith only [alphaBounds.1,alphaBounds.2.2.2,l,h,x]
  refine ⟨n,?_,sub_neg.mpr ((mul_neg_of_pos_of_neg z (n _ ⟨by positivity,le_rfl⟩)).trans_le (sq_nonneg _))⟩
  have e : detK k 0 = t k ^ 2 * B := by
    simp [detK,u,v,a,b,LeanMetric.shift,j,PulseSpeed.A,B,M,m11,m22,LeanMetric.mix];ring
  rw [e]; exact mul_pos (sq_pos_of_pos l) (by linarith)

def test (k y X Y : ℝ) := u k y*X^2 + 2*j k*X*Y + v k y*Y^2

/- BranchID.grow and lowerUnique with the spatial multiplier left variable. -/
theorem grow (hk : k ∈ band) {x y : ℝ} (lo : 0 < x) (xy : x < y) (hi : y < Real.pi)
    {X Y : ℝ} (nz : X ≠ 0 ∨ Y ≠ 0) :
    (1-Real.cos y)*test k x X Y < (1-Real.cos x)*test k y X Y := by
  have a := Real.cos_lt_cos_of_nonneg_of_le_pi lo.le hi.le xy
  have b : 0 < 1-Real.cos x := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (xy.trans hi).le lo
    rw [Real.cos_zero] at h;linarith
  have c : 0 < 1-Real.cos y := by linarith
  have e : Real.sin y*(1-Real.cos x) < Real.sin x*(1-Real.cos y) := by
    have k : (Real.sin x*(1-Real.cos y))^2 - (Real.sin y*(1-Real.cos x))^2 =
        2*(Real.cos x-Real.cos y)*(1-Real.cos x)*(1-Real.cos y) := by
      linear_combination (1-Real.cos y)^2 * Real.sin_sq_add_cos_sq x -
        (1-Real.cos x)^2 * Real.sin_sq_add_cos_sq y
    have z := mul_pos (Real.sin_pos_of_pos_of_lt_pi lo (xy.trans hi)) c
    have r := mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ)<2) (sub_pos.mpr a)) b) c
    by_contra! h
    linarith only [k,r,pow_le_pow_left₀ z.le h 2]
  have w : 0 < X^2 + (pop0*X - radius0*Y)^2 / 361 := by
    by_cases ne : X = 0
    · have rp : 0 < radius0 := by linarith [reference_data.1]
      have nz' := nz.resolve_left (not_not.mpr ne)
      rw [ne,mul_zero,zero_sub,neg_sq]; positivity
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ne) (by positivity)
  have s : 0 ≤ alpha.im * X^2 + beta.im * Y^2 :=
    add_nonneg (mul_nonneg reference_rotors.2.2.2.1.le (sq_nonneg _))
      (mul_nonneg (by linarith [betaBounds.2]) (sq_nonneg _))
  have k := mul_pos (mul_pos (scale hk).1 (sub_pos.mpr a)) w
  have h := add_pos_of_pos_of_nonneg k (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num)
    (mul_nonneg s (sub_pos.mpr e).le))
  simp only [test,u,v,j,PulseSpeed.a,PulseSpeed.b,PulseSpeed.A,B,M,LeanMetric.shift,Real.cos_neg,Real.sin_neg,m11,m22,LeanMetric.mix]
  linear_combination h

theorem lowerUnique (hk : k ∈ band) {x y : ℝ} (lo : 0 < x) (xy : x < y)
    (hi : y < Real.pi/2) (fx : detK k x = 0) (fy : detK k y = 0) : False := by
  have vx := (sep hk).1 x ⟨lo.le,(xy.trans hi).le⟩
  have vy := (sep hk).1 y ⟨(lo.trans xy).le,hi.le⟩
  have w := grow hk lo xy (by linarith [Real.pi_pos]) (X:=v k x) (Y:= -j k) (Or.inl vx.ne)
  have z : test k x (v k x) (-j k) = 0 := by
    unfold test;unfold detK at fx;linear_combination v k x * fx
  have n : test k y (v k x) (-j k) ≤ 0 := by
    apply nonpos_of_mul_nonneg_right _ vy
    unfold test;unfold detK at fy
    linear_combination -(v k x)^2 * fy + sq_nonneg (j k * v k x - v k y * j k)
  rw [z,mul_zero] at w
  exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (Real.cos_le_one x)) n)) w


theorem roots (hk : k ∈ band) :
    ∃ y ∈ Set.Ioo (0:ℝ) (Real.pi/2), detK k y = 0 := by
  have c : Continuous (detK k) := by
    unfold detK u v a b LeanMetric.shift
    fun_prop
  exact intermediate_value_Ioo' (by positivity) c.continuousOn ⟨(sep hk).2.2,(sep hk).2.1⟩

open scoped Classical
def freq (k : ℝ) := if h : k ∈ band then (roots h).choose else 0
theorem spec (hk : k ∈ band) :
    freq k ∈ Set.Ioo (0:ℝ) (Real.pi/2) ∧ detK k (freq k) = 0 := by
  rw [freq,dite_eq_left hk]; exact (roots hk).choose_spec

theorem only (hk : k ∈ band) (x : ℝ) (h : x ∈ Set.Icc (0:ℝ) (Real.pi/2))
    (e : detK k x = 0) : freq k = x := by
  obtain ⟨⟨l,r⟩,f⟩ := spec hk
  obtain ⟨_,m,n⟩ := sep hk
  have g := h.1.lt_of_ne (fun he => m.ne' (he.symm ▸ e))
  have w := h.2.lt_of_ne (fun he => n.ne (he ▸ e))
  exact le_antisymm (not_lt.mp fun z => lowerUnique hk g z r e f)
    (not_lt.mp fun z => lowerUnique hk l z w f e)

theorem connection : freq pivot = BranchID.light := by
  obtain ⟨p,q,h⟩ := BranchID.populated.1
  apply only (show pivot ∈ band from ⟨by unfold pivot; positivity,by unfold pivot; linarith [Real.pi_pos]⟩) _ ⟨p.le,q.le⟩
  simp only [detK,u,v,j,t,pivot,Modes.launchSymbol]
  exact h

theorem tc : Continuous t := by
  unfold t
  simp_rw [Modes.diagonal]
  fun_prop

theorem cont {d : ℝ} (hd : 0 < d) : ContinuousOn freq (Set.Icc d Real.pi) := by
  let P := Set.Icc d Real.pi
  have hp (q : P) : q.val ∈ band := ⟨hd.trans_le q.property.1,q.property.2⟩
  have c : Continuous (fun z : P × ℝ => detK z.1.val z.2) := by
    unfold detK u v j a b LeanMetric.shift
    have := tc
    fun_prop
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_iff_isClosed.mpr
  intro s hs
  have g : IsCompact ((Set.univ : Set P) ×ˢ (Set.Icc 0 (Real.pi/2) ∩ s)) :=
    isCompact_univ.prod (isCompact_Icc.inter_right hs)
  have w := (g.inter_right (isClosed_eq c (continuous_const (y:=(0:ℝ))))).image continuous_fst
  have e : P.domRestrict freq ⁻¹' s = Prod.fst '' (((Set.univ : Set P) ×ˢ
      (Set.Icc 0 (Real.pi/2) ∩ s)) ∩ {z : P × ℝ | detK z.1.val z.2 = 0}) := by
    ext q
    constructor
    · intro h
      exact ⟨(q,freq q.val),⟨⟨Set.mem_univ _,Set.Ioo_subset_Icc_self (spec (hp q)).1,h⟩,
        (spec (hp q)).2⟩,rfl⟩
    · rintro ⟨⟨q,x⟩,⟨⟨_,hx,h⟩,z⟩,rfl⟩
      change freq q.val ∈ s
      rwa [only (hp q) x hx z]
  change IsClosed (P.domRestrict freq ⁻¹' s)
  rw [e]
  exact w.isClosed

def pol (k : ℝ) := j k / (-v k (freq k))

theorem eigen (hk : k ∈ band) :
    0 < pol k ∧ 0 < a (freq k) ∧ a (freq k) < 0.211 := by
  obtain ⟨p,h⟩ := spec hk
  have w := (sep hk).1 _ (Set.Ioo_subset_Icc_self p)
  have l := (scale hk).1
  have m : 0 < j k := mul_pos l constants.2.2.2.2.1
  have r : u k (freq k) < 0 := neg_of_mul_pos_left (show 0 < u k (freq k)*v k (freq k)
      by unfold detK at h; linarith only [h,sq_pos_of_pos m]) w.le
  refine ⟨div_pos m (neg_pos.mpr w),?_,?_⟩
  · have h0 : a (freq k)*v k (freq k) =
        t k * PulseSpeed.A * b (freq k) - (t k)^2 * B := by
      unfold detK at h
      simp only [u,v,j,PulseSpeed.A,B,M,m11,m22,LeanMetric.mix] at h ⊢
      linear_combination h
    have bn : b (freq k) ≤ 0 := by
      have s := Real.sin_pos_of_pos_of_lt_pi p.1 (by linarith [p.2,Real.pi_pos])
      have c := Real.cos_pos_of_mem_Ioo (x:=freq k) ⟨by linarith [p.1,Real.pi_pos],p.2⟩
      have g : 1-Real.cos (freq k) ≤ Real.sin (freq k) := by
        nlinarith [Real.sin_sq_add_cos_sq (freq k),mul_pos c s]
      simp only [b,LeanMetric.shift,Real.cos_neg,Real.sin_neg]
      linarith only [g,s,mul_lt_mul_of_pos_right betaBounds.2 s,
        mul_le_mul_of_nonneg_right betaBounds.1.le (sub_nonneg.mpr (Real.cos_le_one (freq k)))]
    exact pos_of_mul_neg_left (by rw [h0];exact sub_neg.mpr (lt_of_le_of_lt
      (mul_nonpos_of_nonneg_of_nonpos (mul_pos l (by linarith [constants.1] : 0 < PulseSpeed.A)).le bn)
      (mul_pos (sq_pos_of_pos l) (by linarith [constants.2.2.1] : 0 < B)))) w.le
  · unfold u at r
    nlinarith only [r,l,(scale hk).2,constants.2.1]

theorem mixing (hk : k ∈ band) :
    pol k < 0.84 * t k ∧ (alpha * circle (-(freq k))).im < -0.10 := by
  obtain ⟨h,_⟩ := spec hk
  obtain ⟨p,x,y⟩ := eigen hk
  have c := Real.cos_pos_of_mem_Ioo (x:=freq k) ⟨by linarith [h.1,Real.pi_pos],h.2⟩
  have s := Real.sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2,Real.pi_pos])
  simp only [a,LeanMetric.shift,Real.cos_neg,Real.sin_neg] at x y
  have m : 0.36 * Real.sin (freq k) < 1-Real.cos (freq k) := by
    linarith only [x,mul_lt_mul_of_pos_right alphaBounds.2.2.1 s,
      mul_le_mul_of_nonneg_right (show alpha.re ≤ 1 by linarith [alphaBounds.2.1])
        (sub_nonneg.mpr (Real.cos_le_one (freq k)))]
  have z : 0.5 < Real.sin (freq k) := by
    by_contra! bad
    have d : 0.8 < Real.cos (freq k) := by nlinarith only [c,s,bad,Real.sin_sq_add_cos_sq (freq k)]
    nlinarith only [Real.sin_sq_add_cos_sq (freq k), mul_lt_mul_of_pos_right m
      (show 0 < 1+Real.cos (freq k) by linarith),mul_lt_mul_of_pos_left d s,
      mul_le_mul_of_nonneg_left bad s.le]
  have d : 0.44 < Real.cos (freq k) := by
    linarith only [y,Real.sin_le_one (freq k),mul_lt_mul_of_pos_right alphaBounds.2.2.2 s,
      mul_le_mul_of_nonneg_right alphaBounds.1.le (sub_nonneg.mpr (Real.cos_le_one (freq k)))]
  have w : 1-Real.cos (freq k) ≤ 0.65*Real.sin (freq k) := by
    by_contra! bad
    have t := pow_lt_pow_left₀ bad (by positivity) (by decide : (2:ℕ) ≠ 0)
    nlinarith only [t, Real.sin_sq_add_cos_sq (freq k),
      mul_pos (sub_pos.mpr d) (show 0 < 1-Real.cos (freq k) by linarith),
      show Real.cos (freq k) < 1 by linarith]
  have l := (scale hk).1
  have bnd : 0.41 < -v k (freq k) := by
    simp only [v,b,LeanMetric.shift,Real.cos_neg,Real.sin_neg]
    linarith only [w,z,mul_pos l (show 0 < B by linarith [constants.2.2.1]),
      mul_lt_mul_of_pos_right betaBounds.2 s,
      mul_le_mul_of_nonneg_right betaBounds.1.le (sub_nonneg.mpr (Real.cos_le_one (freq k)))]
  constructor
  · apply (div_lt_iff₀ (by linarith : 0 < -v k (freq k))).mpr
    unfold j
    linarith only [mul_lt_mul_of_pos_right bnd l,mul_lt_mul_of_pos_left constants.2.2.2.2.2 l,l]
  · simp only [Complex.mul_im,circle,Real.cos_neg,Real.sin_neg]
    have g : Real.cos (freq k) < 0.88 := by nlinarith only [z,Real.sin_sq_add_cos_sq (freq k)]
    nlinarith only [z,g,s,c,alphaBounds.1,alphaBounds.2.2.2]

open LightDeflection.ModeIndex (deltaA deltaB deltaM deltaShift)
def stiffK (k : ℝ) := 1 + (pop0 - radius0 * pol k)^2 / 361
def wt (k : ℝ) := (alpha * circle (-freq k)).im + pol k ^ 2 * (beta * circle (-freq k)).im
def force (k : ℝ) := pol k ^ 2 * deltaShift (freq k) -
    t k * (deltaA - 2*deltaM*pol k + deltaB*pol k^2)
def num (k : ℝ) := χref * force k +
    2*((stiffK k - 1)/stiffK k * ClockBend.factor)*wt k

theorem negative (hk : k ∈ band) : wt k < 0 ∧ num k < 0 := by
  obtain ⟨l,h⟩ := scale hk
  have p := (eigen hk).1
  obtain ⟨q,r⟩ := mixing hk
  have m : pol k ^ 2 < 0.126 * t k := by
    nlinarith only [pow_lt_pow_left₀ q p.le (by decide : (2:ℕ) ≠ 0),h,l]
  have n : wt k < 0 := by
    unfold wt
    linarith only [m,h,r,mul_le_mul_of_nonneg_left
      (imRange beta reference_rotors.2.1 (freq k)).2 (sq_nonneg (pol k))]
  have z : 0 < Real.cos (freq k) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [(spec hk).1.1,Real.pi_pos],(spec hk).1.2⟩
  obtain ⟨c,d,e,f⟩ := ModeIndex.rotorBounds
  have g : 1 - Real.cos (freq k) + Matter.C / Matter.S * Real.sin (freq k) < 1.8 := by
    linarith only [f,z,mul_le_mul_of_nonneg_left (Real.sin_le_one (freq k)) e.le]
  have ds : deltaShift (freq k) < 0.112 := by
    unfold deltaShift
    linarith only [d,mul_lt_mul_of_pos_left g c]
  obtain ⟨a,_,b,_,_,v⟩ := ModeIndex.materialBounds
  have u : 0.019 < deltaA - 2*deltaM*pol k + deltaB*pol k^2 := by
    linarith only [h,a,m,mul_neg_of_neg_of_pos v p,mul_lt_mul_of_pos_right b (sq_pos_of_pos p)]
  have neg : force k < 0 := by
    unfold force
    linarith only [l,m,mul_lt_mul_of_pos_left u l,mul_lt_mul_of_pos_left ds (sq_pos_of_pos p)]
  have st : 1 ≤ stiffK k := by unfold stiffK; nlinarith [sq_nonneg (pop0-radius0*pol k)]
  refine ⟨n,add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (by norm_num) neg) ?_⟩
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (mul_nonneg
    (div_nonneg (sub_nonneg.mpr st) (by linarith)) ClockBend.factorPos.le)) n.le

/-- Longitudinal slope and transverse curvature of the C19 symbol at pitch k. -/
def forward (k : ℝ) := dt^2 * (32 * Real.sin k + 8 * Real.sin (2*k))
def crossK (k : ℝ) := dt^2 * (32 * Real.cos k + 16)
def coeff (k : ℝ) := 2 * crossK k * num k / ((forward k)^2 * stiffK k)
def residual (C k : ℝ) := 2 * crossK k * num k - C * ((forward k)^2 * stiffK k)

theorem geometry (k : ℝ) :
    HasDerivAt t (forward k) k ∧
    HasDerivAt (deriv (fun p => dt^2 * MaxwellRay.oblique k p)) (crossK k) 0 := by
  have d (x : ℝ) := hasDerivAt_id' x
  constructor
  · unfold t
    simp_rw [Modes.diagonal]
    convert ((((d k).cos.const_sub 1).const_mul 32).add
      ((((d k).const_mul 2).cos.const_sub 1).const_mul 4)).const_mul (dt^2) using 1
    unfold forward;ring
  · let g := fun x => dt^2 * (32*Real.cos k * Real.sin x + 8*Real.sin (2*x))
    have eq : deriv (fun p => dt^2 * MaxwellRay.oblique k p) = g := by
      funext p
      apply HasDerivAt.deriv
      simp_rw [MaxwellRay.plane]
      convert ((((((d p).cos.const_mul (Real.cos k)).const_sub 1).const_mul 32).add_const
        (4*(1-Real.cos (2*k)))).add ((((d p).const_mul 2).cos.const_sub 1).const_mul 4)).const_mul
        (dt^2) using 1
      unfold g;ring
    rw [eq]
    convert ((((d 0).sin.const_mul (32*Real.cos k)).add
      (((d 0).const_mul 2).sin.const_mul 8)).const_mul (dt^2)) using 1
    simp [crossK]; ring_nf; simp

theorem denominator (p : 0 < k) (q : k < Real.pi) : 0 < (forward k)^2 * stiffK k := by
  have v : 0 < forward k := by
    rw [forward,Real.sin_two_mul]
    apply mul_pos (by norm_num [dt])
    nlinarith only [Real.sin_pos_of_pos_of_lt_pi p q,Real.neg_one_le_cos k]
  exact mul_pos (sq_pos_of_pos v) (by unfold stiffK; positivity)

theorem longSide (h : 0 < k) (q : k < 2*(Real.pi/3)) : coeff k < 0 := by
  have p : k < Real.pi := by linarith [Real.pi_pos]
  have g := Real.cos_lt_cos_of_nonneg_of_le_pi h.le (by linarith [Real.pi_pos]) q
  rw [Real.cos_two_mul,Real.cos_pi_div_three] at g
  have w : 0 < crossK k := by
    unfold crossK; exact mul_pos (by norm_num [dt]) (by linarith)
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (negative ⟨h,p.le⟩).2)
    (denominator h p)

theorem rc (C : ℝ) : ContinuousOn (residual C) (Set.Icc (2*(Real.pi/3)) Real.pi) := by
  have hf := cont (d:=2*(Real.pi/3)) (by positivity)
  have ht := tc
  have hp : ContinuousOn pol (Set.Icc (2*(Real.pi/3)) Real.pi) := by
    unfold pol
    refine ContinuousOn.div (f:=j) (g:=fun x => -v x (freq x)) ?_ ?_ ?_
    · unfold j; fun_prop
    · unfold v b LeanMetric.shift; fun_prop
    · intro x hx
      have b : x ∈ band := ⟨lt_of_lt_of_le (by positivity) hx.1,hx.2⟩
      exact (neg_pos.mpr ((sep b).1 _ (Set.Ioo_subset_Icc_self (spec b).1))).ne'
  have hs : ContinuousOn stiffK (Set.Icc (2*(Real.pi/3)) Real.pi) := by
    unfold stiffK; fun_prop
  have hd : ContinuousOn (fun k => (stiffK k - 1)/stiffK k)
      (Set.Icc (2*(Real.pi/3)) Real.pi) :=
    (hs.sub continuousOn_const).div hs (fun x _ => by unfold stiffK; positivity)
  unfold residual forward crossK num force wt deltaShift
  simp only [Complex.mul_im,circle]
  fun_prop

/-- An intermediate-value crossing on the continuous low branch.
The singular endpoint π is used only for the cleared residual. -/
theorem anyPositive {C : ℝ} (hc : 0 < C) : ∃ k ∈ Set.Ioo (2*(Real.pi/3)) Real.pi,
    0 < forward k ∧ crossK k < 0 ∧ coeff k = C := by
  have a : 2*(Real.pi/3) < Real.pi := by linarith [Real.pi_pos]
  have l : residual C (2*(Real.pi/3)) < 0 := by
    have z : crossK (2*(Real.pi/3)) = 0 := by
      rw [crossK,Real.cos_two_mul,Real.cos_pi_div_three];ring
    rw [residual,z, mul_zero, zero_mul]
    linarith only [mul_pos hc (denominator (by positivity) a)]
  have r : 0 < residual C Real.pi := by
    have z : forward Real.pi = 0 := by simp [forward,Real.sin_two_mul]
    have q : crossK Real.pi < 0 := by norm_num [crossK,dt]
    rw [residual,z]
    have e := (negative (k:=Real.pi) ⟨Real.pi_pos,le_rfl⟩).2
    nlinarith only [mul_pos_of_neg_of_neg q e]
  obtain ⟨k,⟨h,g⟩,e⟩ := intermediate_value_Ioo a.le (rc C) (show (0:ℝ) ∈
    Set.Ioo (residual C (2*(Real.pi/3))) (residual C Real.pi) from ⟨l,r⟩)
  have p : 0 < k := lt_trans (by positivity) h
  refine ⟨k,⟨h,g⟩,?_,?_,(div_eq_iff (denominator p g).ne').mpr (sub_eq_zero.mp e)⟩
  · rw [forward,Real.sin_two_mul]
    apply mul_pos (by norm_num [dt])
    nlinarith only [Real.sin_pos_of_pos_of_lt_pi p g,Real.neg_one_le_cos k]
  · have s := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) g.le h
    rw [Real.cos_two_mul,Real.cos_pi_div_three] at s
    exact mul_neg_of_pos_of_neg (by norm_num [dt]) (by linarith)

theorem shortMatch : ∃ k ∈ Set.Ioo (2*(Real.pi/3)) Real.pi,
    0 < forward k ∧ crossK k < 0 ∧ coeff k = 4 := anyPositive (by norm_num)

#print axioms connection
#print axioms geometry
#print axioms longSide
#print axioms shortMatch

theorem anchor : coeff pivot = MaxwellRay.coefficientIn := by
  obtain ⟨nz,id,_⟩ := rowIdentities BranchID.populated.1.2.2
  have z : t pivot = t₀ := by rw [t,pivot,Modes.launchSymbol]
  have r : pol pivot = ratio BranchID.light := by
    rw [pol,connection,j,v,z]
    change mix0 / (-rowB BranchID.light) = _
    rw [id,div_eq_iff (neg_ne_zero.mpr nz)]
    ring
  have s : stiffK pivot = PulseComparison.stiffness BranchID.light := by
    rw [stiffK,r,stiffnessForm]
  have f : forward pivot = slopeK := rfl
  have w : crossK pivot = dt^2*32 := by
    rw [crossK,pivot,Real.cos_pi_div_three];ring
  have m : num pivot = ModeTarget.numerator BranchID.light := by
    rw [num,force,wt,r,s,z,connection]
    unfold ModeTarget.numerator ModeIndex.drive MaxwellRay.drag MaxwellRay.share MaxwellRay.areaW speedWeight
    ring
  rw [coeff,m,w,f,s,MaxwellRay.coefficientIn,ModeTarget.reduction,MaxwellRay.bendScale]
  unfold MaxwellRay.carrier
  ring

theorem fixedPopulation (u p : FlatClock.Site → ℝ) (i : FlatClock.Site)
    (eq : 12*FlatClock.L (fun j => Stage2.radius 0 (u j)) i +
      (Stage2.w (Stage2.radius 0 (u i)^2) + p i - Stage2.K)*Stage2.radius 0 (u i) = 0) :
    p i = pop0^2 := by
  rw [(Stage2.population_iff 0 u p i (by norm_num [Stage2.radius])).mp eq, Modes.base.1]
  simp [Stage2.population,Stage2.radius,Stage2.K]

theorem rescale (h : 0 < k) (q : k < 2*(Real.pi/3)) {s : ℝ} (p : 0 < s) :
    coeff k / s < 0 := div_neg_of_neg_of_pos (longSide h q) p

#print axioms anchor
#print axioms fixedPopulation

/-- Projected frozen symbol as in MaxwellRay.coupled with variable pitch. -/
def coupled (k : ℝ) (i : CubicSite) (w p r s : ℝ) :=
  LeanMetric.shift alpha (-(freq k-s*w)) + (pol k)^2 * ModeIndex.beat i (freq k-s*w) s -
    (t (k+s*p) + (ModeIndex.first i s - 1 - 2 * ModeIndex.cross i s * pol k +
      ModeIndex.second i s * (pol k)^2) * t (k+s*p+s*r))

def gain (k : ℝ) := (stiffK k - 1)/stiffK k * ClockBend.factor
def delay (k : ℝ) := -2*wt k / (forward k * stiffK k)
def response (k : ℝ) := num k / (forward k * stiffK k)

theorem stiffForm (k : ℝ) :
    stiffK k = PulseSpeed.A - 2*M*pol k + B*(pol k)^2 := by
  unfold stiffK PulseSpeed.A M B m11 m22 LeanMetric.mix
  ring

theorem onShell (hk : k ∈ band) (i : CubicSite) (w p r : ℝ) :
    coupled k i w p r 0 = 0 := by
  obtain ⟨_,fa,fb,fm,fv⟩ := ModeIndex.start i (freq k)
  have vn := ((sep hk).1 _ (Set.Ioo_subset_Icc_self (spec hk).1)).ne
  have eq := (spec hk).2
  have z : u k (freq k) + 2*j k*pol k + v k (freq k)*(pol k)^2 = 0 := by
    unfold pol
    unfold detK at eq
    field_simp
    linear_combination eq
  simp only [coupled,zero_mul,sub_zero,add_zero,fa,fb,fm,fv]
  unfold u v j a at z
  linear_combination z

theorem transport {i : CubicSite} (hi : i ≠ 0) (k n q w p : ℝ) (hf : 0 < forward k) :
    deriv (coupled k i w p (-ClockBend.factor*n*q)) 0 = 0 ↔
    p - gain k*n*q + (w - gain k * Matter.dclock i) * delay k =
      response k * Matter.dclock i := by
  let r := -ClockBend.factor*n*q
  let y := freq k
  have hx := ((hasDerivAt_id' (0:ℝ)).mul_const w).const_sub y
  have hz : HasDerivAt (fun x => LeanMetric.shift alpha (-x))
      (-2*(alpha*circle (-y)).im) (y-0*w) := by simpa using derivativeRow alpha y
  have u := (hz.comp 0 hx).add ((MaxwellRay.mixedBeat hi y w).const_mul ((pol k)^2))
  obtain ⟨da,db,dm,_⟩ := ModeIndex.rates hi y
  have g := (((da.sub_const 1).sub ((dm.const_mul 2).mul_const (pol k))).add
    (db.mul_const ((pol k)^2)))
  have pitchD (x : ℝ) : HasDerivAt (fun s : ℝ => t (k+s*x)) (forward k*x) 0 := by
    have d := ((hasDerivAt_id' (0:ℝ)).mul_const x).const_add k
    have e : HasDerivAt t (forward k) (k+0*x) := by simpa using (geometry k).1
    simpa only [one_mul,Function.comp_def] using e.comp 0 d
  have v := (pitchD p).add (g.mul (pitchD (p+r)))
  obtain ⟨_,fa,fb,fm,_⟩ := ModeIndex.start i y
  have m : χref * Matter.dclock i = c19SliceKernel i := by
    unfold Matter.dclock;field_simp
  have d : HasDerivAt (coupled k i w p r)
      (2*wt k*w + force k * (χref*Matter.dclock i) -
        forward k * (stiffK k * p + (stiffK k-1)*r)) 0 := by
    convert u.sub v using 1
    · funext s
      simp only [coupled,Pi.sub_apply,Pi.mul_apply,Pi.add_apply,Function.comp_apply,y]
      rw [mul_add s p,← add_assoc k]
    · simp only [Pi.add_apply,Pi.sub_apply,zero_mul,add_zero,fa,fb,fm,m,stiffForm]
      unfold wt force y
      ring
  have hs : 0 < stiffK k := by unfold stiffK; positivity
  rw [d.deriv]
  unfold gain delay response num r
  field_simp
  constructor
  · intro h
    linear_combination -(stiffK k)*h
  · intro h
    apply mul_left_cancel₀ hs.ne'
    linear_combination -h

open Filter Topology

theorem integrated {b : ℝ} (hb : 0 < b) (k : ℝ) :
    Tendsto (fun L => b / mu * (-(crossK k / forward k *
      deriv (LightDeflection.angle (response k) mu b L) 0))) atTop (𝓝 (coeff k)) := by
  have h := ((LightDeflection.distant (response k) mu b).const_mul
    (crossK k / forward k)).neg.const_mul (b / mu)
  have hm := mu_pos
  rw [show b / mu * -(crossK k / forward k * -(2 * response k * mu / b)) = coeff k by
    unfold coeff response
    field_simp] at h
  exact h

#print axioms onShell
#print axioms transport
#print axioms integrated

end LightDeflection.PitchScan
