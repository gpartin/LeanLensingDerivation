import LightDeflection.ModeIndex
import LightDeflection.PulseArm
noncomputable section
namespace LightDeflection.BranchID
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic hiding ratio
open LightDeflection.Dynamic.Flyby hiding rotor
open LightDeflection.Dynamic.Flyby.Modes hiding A B
open LightDeflection.PulseSpeed
open LightDeflection.MaxwellReuse
open LightDeflection.PulseComparison
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 330000

/-- Parameter of a family of uniform reference states, not elapsed time. -/
abbrev Path := Set.Icc (0:ℝ) 1
def empty : Path := ⟨0,by constructor <;> norm_num⟩
def full : Path := ⟨1,by constructor <;> norm_num⟩
def R (q : Path) := Real.sqrt (361 + q.val * (radius0^2-361))
def Pm (q : Path) := Real.sqrt (q.val * pop0^2)
def ca (q : Path) := rotor dt (massA (R q) (Pm q))
def cb (q : Path) := rotor dt (massB (R q) (Pm q))
def row (w : ℂ) (y : ℝ) := LeanMetric.shift w (-y)
def u (q : Path) (y : ℝ) := row (ca q) y - t₀ * m11 (Pm q)
def v (q : Path) (y : ℝ) := row (cb q) y - t₀ * m22 (R q)
def j (q : Path) := t₀ * LeanMetric.mix (R q) (Pm q)
def F (q : Path) (y : ℝ) := u q y * v q y - j q ^ 2

theorem original (q : Path) (y : ℝ) :
    F q y = LeanMetric.det (ca q) (cb q) (R q) (Pm q) t₀ (-y) := rfl

theorem sizes (q : Path) :
    (R q)^2 = 361 + q.val * (radius0^2-361) ∧ (Pm q)^2 = q.val * pop0^2 ∧
      15 < R q ∧ R q ≤ 19 ∧ 0 ≤ Pm q ∧ Pm q ≤ 8 := by
  obtain ⟨l,h⟩ := q.property
  have t : 225 < 361 + q.val * (radius0^2-361) ∧ 361 + q.val * (radius0^2-361) ≤ 361 := by
    unfold radius0; constructor <;> linarith
  have r : R q ^2 = _ := Real.sq_sqrt (show 0 ≤ 361 + q.val * (radius0^2-361) by linarith)
  have p : Pm q ^2 = _ := Real.sq_sqrt (show 0 ≤ q.val * pop0^2 by positivity)
  have a : 0 ≤ R q := Real.sqrt_nonneg _
  have b : 0 ≤ Pm q := Real.sqrt_nonneg _
  refine ⟨r,p,by nlinarith,by nlinarith,b,?_⟩
  nlinarith only [p,mul_le_mul_of_nonneg_right h (sq_nonneg pop0),reference_data.2.2.2.1,reference_data.2.2.1]

theorem masses (q : Path) :
    0 ≤ massA (R q) (Pm q) ∧ massA (R q) (Pm q) ≤ 64 ∧
    290 ≤ massB (R q) (Pm q) ∧ massB (R q) (Pm q) ≤ 361 := by
  have a (r p : ℝ) : massA r p = radial (r^2) + p^2 := by
    simp [massA,loadR,Complex.normSq_ofReal,pow_two]
  have b (r p : ℝ) : massB r p = r^2 + p^2 := by
    simp [massB,loadP,Complex.normSq_ofReal,pow_two]
  obtain ⟨r,p,_⟩ := sizes q
  obtain ⟨_,_,_,_,l,_,s,t⟩ := reference_data
  rw [a] at l
  rw [b] at s t
  have w : radial (R q ^ 2) = q.val^5 * radial (radius0^2) := by rw [r]; unfold radial;ring
  have n : radial (radius0^2) ≤ 0 := by norm_num [radial,radius0]
  have k : q.val^5 ≤ q.val := pow_le_of_le_one q.property.1 q.property.2 (by decide)
  have z := q.property.1
  have h := q.property.2
  rw [a,b,w,p,r]
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonpos_right k n,mul_le_mul_of_nonneg_left l.le z,z]
  · nlinarith only [mul_nonpos_of_nonneg_of_nonpos (pow_nonneg z 5) n,p,
      (sizes q).2.2.2.2.1,(sizes q).2.2.2.2.2]
  · linarith only [mul_le_mul_of_nonneg_left s.le z,h]
  · linarith only [mul_le_mul_of_nonneg_left (show radius0^2+pop0^2 ≤ 361 by linarith) z]

theorem clocks (q : Path) :
    0.9 < (ca q).re ∧ 0 ≤ (ca q).im ∧ (ca q).im < 0.45 ∧
    0.5 ≤ (cb q).re ∧ (cb q).re < 0.6 ∧ 0.8 < (cb q).im := by
  obtain ⟨a,b,c,d⟩ := masses q
  have facts (m : ℝ) (lo : 0 ≤ m) (hi : m ≤ 361) :
      0 ≤ (rotor dt m).im ∧ (rotor dt m).re^2+(rotor dt m).im^2 = 1 := by
    have t := (rotor_laws dt m (mul_nonneg lo (by unfold dt;linarith))).1
    exact ⟨mul_nonneg (by norm_num [dt]) (Real.sqrt_nonneg _),unitParts t⟩
  obtain ⟨a1,a2⟩ := facts _ a (by linarith)
  obtain ⟨b1,b2⟩ := facts _ (show 0 ≤ massB (R q) (Pm q) by linarith) d
  have e : 0.9 < (ca q).re := by simp only [ca,rotor,dt];linarith
  have f : 0.5 ≤ (cb q).re := by simp only [cb,rotor,dt];linarith
  have g : (cb q).re < 0.6 := by simp only [cb,rotor,dt];linarith
  unfold ca cb at *
  exact ⟨e,a1,by nlinarith only [a2,e],f,g,by nlinarith only [b2,b1,f,g]⟩

theorem sep (q : Path) :
    (∀ y : ℝ, 0 ≤ y → y ≤ Real.pi/2 → v q y < 0) ∧
    (∀ y : ℝ, Real.pi/2 ≤ y → y ≤ Real.pi → 0 < u q y) ∧
    0 < F q 0 ∧ F q (Real.pi/2) < 0 ∧ 0 < F q Real.pi := by
  obtain ⟨e,_,a,b,c,d⟩ := clocks q
  obtain ⟨_,_,r,r',p,p'⟩ := sizes q
  have ta : t₀ * m11 (Pm q) < 0.08 := by unfold t₀ dt m11;nlinarith only [p,p']
  have tb : 0 < t₀ * m22 (R q) := by unfold t₀ dt m22;nlinarith only [r]
  have l (y : ℝ) (hy : 0 ≤ y) (z : y ≤ Real.pi/2) : v q y < 0 := by
    have s := Real.sin_nonneg_of_nonneg_of_le_pi hy (show y ≤ Real.pi by linarith [Real.pi_pos])
    have k := Real.cos_nonneg_of_mem_Icc (show y ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
      ⟨by linarith [Real.pi_pos],z⟩)
    have w : 1-Real.cos y ≤ Real.sin y := by nlinarith only [s,k,Real.sin_sq_add_cos_sq y,mul_nonneg s k]
    simp only [v,row,LeanMetric.shift,Real.cos_neg,Real.sin_neg]
    linarith only [tb,s,w,mul_le_mul_of_nonneg_right c.le (sub_nonneg.mpr (Real.cos_le_one y)),
      mul_le_mul_of_nonneg_right d.le s]
  have h (y : ℝ) (hy : Real.pi/2 ≤ y) (z : y ≤ Real.pi) : 0 < u q y := by
    have k : Real.cos y ≤ 0 := by
      rw [← Real.cos_pi_div_two]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) z hy
    simp only [u,row,LeanMetric.shift,Real.cos_neg,Real.sin_neg]
    linarith only [ta,e,a,mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (ca q).re by linarith) k,
      mul_le_mul_of_nonneg_left (Real.sin_le_one y) (clocks q).2.1]
  refine ⟨l,h,?_,?_,?_⟩
  · have z : F q 0 = t₀^2 * R q^2 / 361 := by
      simp [F,u,v,row,LeanMetric.shift,j,m11,m22,LeanMetric.mix];ring
    rw [z]; have t : 0 < R q := by linarith
    unfold t₀ dt
    positivity
  · exact sub_neg.mpr ((mul_neg_of_pos_of_neg (h _ le_rfl (by linarith [Real.pi_pos]))
      (l _ (by positivity) le_rfl)).trans_le (sq_nonneg _))
  · have m : 1 < u q Real.pi := by simp [u,row,LeanMetric.shift];linarith only [e,ta]
    have n : 1 < v q Real.pi := by
      simp [v,row,LeanMetric.shift,t₀,dt,m22]
      nlinarith only [b,r,r']
    have t : 0 ≤ j q ∧ j q < 1 := by
      have rp : 0 < R q := by linarith
      unfold j t₀ dt LeanMetric.mix
      exact ⟨by positivity, by linarith only [mul_le_mul p' r' rp.le (by norm_num)]⟩
    unfold F
    nlinarith only [m,n,t.1,t.2,mul_lt_mul_of_pos_right m (show 0 < v q Real.pi by linarith)]

theorem smooth : Continuous (fun z : Path × ℝ => F z.1 z.2) := by
  have r : Continuous R := by unfold R;fun_prop
  have p : Continuous Pm := by unfold Pm;fun_prop
  have a : Continuous (fun q => massA (R q) (Pm q)) := by
    simp only [massA,loadR,radial,Complex.normSq_ofReal];fun_prop
  have b : Continuous (fun q => massB (R q) (Pm q)) := by
    simp only [massB,loadP,Complex.normSq_ofReal];fun_prop
  have h (f : Path → ℝ) (c : Continuous f) :
      Continuous (fun z : Path × ℝ => row (rotor dt (f z.1)) z.2) := by
    simp only [row,LeanMetric.shift,rotor];fun_prop
  have au : Continuous (fun z : Path × ℝ => u z.1 z.2) :=
    (h _ a).sub (by unfold m11;fun_prop)
  have bv : Continuous (fun z : Path × ℝ => v z.1 z.2) :=
    (h _ b).sub (by unfold m22;fun_prop)
  exact (au.mul bv).sub (by unfold j LeanMetric.mix;fun_prop)

theorem existsBoth (q : Path) :
    (∃ y ∈ Set.Ioo 0 (Real.pi/2), F q y = 0) ∧
    (∃ y ∈ Set.Ioo (Real.pi/2) Real.pi, F q y = 0) := by
  have f : Continuous (F q) := by
    have c : Continuous (fun y : ℝ => (q,y)) := continuous_const.prodMk continuous_id
    have k := smooth.comp c
    simpa only [Function.comp_def] using k
  obtain ⟨_,_,a,b,c⟩ := sep q
  exact ⟨intermediate_value_Ioo' (by positivity) f.continuousOn ⟨b,a⟩,
    intermediate_value_Ioo (by linarith [Real.pi_pos]) f.continuousOn ⟨b,c⟩⟩

def test (q : Path) (y X Y : ℝ) := u q y*X^2 + 2*j q*X*Y + v q y*Y^2

theorem grow (q : Path) {x y : ℝ} (lo : 0 < x) (xy : x < y) (hi : y < Real.pi)
    {X Y : ℝ} (nz : X ≠ 0 ∨ Y ≠ 0) :
    (1-Real.cos y)*test q x X Y < (1-Real.cos x)*test q y X Y := by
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
  have w : 0 < X^2 + (Pm q*X - R q*Y)^2 / 361 := by
    by_cases ne : X = 0
    · have rp : 0 < R q := by linarith [(sizes q).2.2.1]
      have nz' := nz.resolve_left (not_not.mpr ne)
      rw [ne,mul_zero,zero_sub,neg_sq]; positivity
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ne) (by positivity)
  have s : 0 ≤ (ca q).im * X^2 + (cb q).im * Y^2 :=
    add_nonneg (mul_nonneg (clocks q).2.1 (sq_nonneg _))
      (mul_nonneg (by linarith [(clocks q).2.2.2.2.2]) (sq_nonneg _))
  have k := mul_pos (mul_pos (show 0 < t₀ by norm_num [t₀,dt]) (sub_pos.mpr a)) w
  have h := add_pos_of_pos_of_nonneg k (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num)
    (mul_nonneg s (sub_pos.mpr e).le))
  simp only [test,u,v,j,row,LeanMetric.shift,Real.cos_neg,Real.sin_neg,m11,m22,LeanMetric.mix]
  linear_combination h

theorem lowerUnique (q : Path) {x y : ℝ} (lo : 0 < x) (xy : x < y)
    (hi : y < Real.pi/2) (fx : F q x = 0) (fy : F q y = 0) : False := by
  have vx := (sep q).1 x lo.le (xy.trans hi).le
  have vy := (sep q).1 y (lo.trans xy).le hi.le
  have w := grow q lo xy (by linarith [Real.pi_pos]) (X:=v q x) (Y:= -j q) (Or.inl vx.ne)
  have z : test q x (v q x) (-j q) = 0 := by
    unfold test;unfold F at fx;linear_combination v q x * fx
  have n : test q y (v q x) (-j q) ≤ 0 := by
    apply nonpos_of_mul_nonneg_right _ vy
    unfold test;unfold F at fy
    linear_combination -(v q x)^2 * fy + sq_nonneg (j q * v q x - v q y * j q)
  rw [z,mul_zero] at w
  exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (Real.cos_le_one x)) n)) w

theorem upperUnique (q : Path) {x y : ℝ} (lo : Real.pi/2 < x) (xy : x < y)
    (hi : y < Real.pi) (fx : F q x = 0) (fy : F q y = 0) : False := by
  have ux := (sep q).2.1 x lo.le (xy.trans hi).le
  have uy := (sep q).2.1 y (lo.trans xy).le hi.le
  have w := grow q (by linarith [Real.pi_pos] : 0 < x) xy hi (X:= -j q) (Y:=u q y) (Or.inr uy.ne')
  have z : test q y (-j q) (u q y) = 0 := by
    unfold test;unfold F at fy;linear_combination u q y * fy
  have n : 0 ≤ test q x (-j q) (u q y) := by
    apply nonneg_of_mul_nonneg_right _ ux
    unfold test;unfold F at fx
    linear_combination -(u q y)^2 * fx + sq_nonneg (u q x * j q - j q * u q y)
  rw [z,mul_zero] at w
  exact (not_lt.mpr (mul_nonneg (sub_nonneg.mpr (Real.cos_le_one y)) n)) w

def low (q : Path) : ℝ := (existsBoth q).1.choose
def high (q : Path) : ℝ := (existsBoth q).2.choose
theorem lowSpec (q : Path) :
    low q ∈ Set.Ioo 0 (Real.pi/2) ∧ F q (low q) = 0 := (existsBoth q).1.choose_spec
theorem highSpec (q : Path) :
    high q ∈ Set.Ioo (Real.pi/2) Real.pi ∧ F q (high q) = 0 := (existsBoth q).2.choose_spec

theorem lowOnly (q : Path) {x : ℝ} (h : x ∈ Set.Icc 0 (Real.pi/2)) (e : F q x = 0) :
    low q = x := by
  obtain ⟨⟨l,r⟩,f⟩ := lowSpec q
  obtain ⟨_,_,a,b,_⟩ := sep q
  have u := h.1.lt_of_ne (fun he => a.ne' (he.symm ▸ e))
  have w := h.2.lt_of_ne (fun he => b.ne (he ▸ e))
  exact le_antisymm (not_lt.mp fun k => lowerUnique q u k r e f)
    (not_lt.mp fun k => lowerUnique q l k w f e)

theorem highOnly (q : Path) {x : ℝ} (h : x ∈ Set.Icc (Real.pi/2) Real.pi) (e : F q x = 0) :
    high q = x := by
  obtain ⟨⟨l,r⟩,f⟩ := highSpec q
  obtain ⟨_,_,_,b,c⟩ := sep q
  have u := h.1.lt_of_ne (fun he => b.ne (he.symm ▸ e))
  have w := h.2.lt_of_ne (fun he => c.ne' (he ▸ e))
  exact le_antisymm (not_lt.mp fun k => upperUnique q u k r e f)
    (not_lt.mp fun k => upperUnique q l k w f e)

theorem continuousRoot (f : Path → ℝ) (a b : ℝ)
    (root : ∀ q, f q ∈ Set.Ioo a b ∧ F q (f q) = 0)
    (only : ∀ q x, x ∈ Set.Icc a b → F q x = 0 → f q = x) : Continuous f := by
  apply continuous_iff_isClosed.mpr
  intro s hs
  have g : IsCompact ((Set.univ : Set Path) ×ˢ (Set.Icc a b ∩ s)) :=
    isCompact_univ.prod (isCompact_Icc.inter_right hs)
  have k := (g.inter_right (isClosed_eq smooth (continuous_const (y:=(0:ℝ))))).image continuous_fst
  have e : f ⁻¹' s = Prod.fst '' (((Set.univ : Set Path) ×ˢ (Set.Icc a b ∩ s)) ∩
      {z : Path × ℝ | F z.1 z.2 = 0}) := by
    ext q
    constructor
    · intro h
      exact ⟨(q,f q),⟨⟨Set.mem_univ _,Set.Ioo_subset_Icc_self (root q).1,h⟩,(root q).2⟩,rfl⟩
    · rintro ⟨⟨q,x⟩,⟨⟨_,hx,h⟩,z⟩,rfl⟩
      change f q ∈ s
      rwa [only q x hx z]
  rw [e]
  exact k.isClosed

theorem tracks : Continuous low ∧ Continuous high :=
  ⟨continuousRoot low _ _ lowSpec (fun q _ => lowOnly q),
   continuousRoot high _ _ highSpec (fun q _ => highOnly q)⟩

/-- Each polarization is a continuous, nonzero representative of the
    null space, with no division by the vanishing vacuum coupling. -/
def X (q : Path) := -v q (low q)
def Y (q : Path) := -u q (high q)

def Eigenpair (q : Path) (y a b : ℝ) :=
  (a ≠ 0 ∨ b ≠ 0) ∧ u q y * a + j q * b = 0 ∧ j q * a + v q y * b = 0

theorem vectors (q : Path) :
    0 < X q ∧ Y q < 0 ∧ Eigenpair q (low q) (X q) (j q) ∧ Eigenpair q (high q) (j q) (Y q) := by
  obtain ⟨⟨a,b⟩,r⟩ := lowSpec q
  obtain ⟨⟨c,d⟩,s⟩ := highSpec q
  have x : 0 < X q := neg_pos.mpr ((sep q).1 _ a.le b.le)
  have y : Y q < 0 := neg_neg_of_pos ((sep q).2.1 _ c.le d.le)
  refine ⟨x,y,⟨Or.inl x.ne',?_,?_⟩,⟨Or.inr y.ne,?_,?_⟩⟩
  · unfold X;unfold F at r;linear_combination -r
  · unfold X;ring
  · unfold Y;ring
  · unfold Y;unfold F at s;linear_combination -s

theorem vectorTracks : Continuous X ∧ Continuous Y ∧ Continuous j := by
  obtain ⟨l,h⟩ := tracks
  have r : Continuous R := by unfold R;fun_prop
  have p : Continuous Pm := by unfold Pm;fun_prop
  have a : Continuous (fun q => massA (R q) (Pm q)) := by
    simp only [massA,loadR,radial,Complex.normSq_ofReal];fun_prop
  have b : Continuous (fun q => massB (R q) (Pm q)) := by
    simp only [massB,loadP,Complex.normSq_ofReal];fun_prop
  refine ⟨?_,?_,?_⟩
  · unfold X; simp only [v,row,LeanMetric.shift,cb,rotor,m22];fun_prop
  · unfold Y; simp only [u,row,LeanMetric.shift,ca,rotor,m11];fun_prop
  · unfold j LeanMetric.mix;fun_prop

theorem endpoints :
    R empty = 19 ∧ Pm empty = 0 ∧ R full = radius0 ∧ Pm full = pop0 := by
  have x := (sizes empty).2.2.1
  have z := (sizes empty).1
  change R empty ^ 2 = 361 + (0:ℝ)*_ at z
  refine ⟨by nlinarith,by simp [Pm,empty],?_,?_⟩
  · simpa [R,full] using Real.sqrt_sq reference_data.1.le
  · simpa [Pm,full] using Real.sqrt_sq reference_data.2.2.1.le

theorem vacuum :
    low empty = Modes.phase ∧ ca empty = 1 ∧ j empty = 0 ∧
    X empty ≠ 0 ∧ Y empty ≠ 0 ∧ high empty ≠ Modes.phase := by
  obtain ⟨r,p,_⟩ := endpoints
  have a : ca empty = 1 := by
    rw [ca,r,p]
    apply Complex.ext <;> norm_num [rotor,dt,massA,loadR,radial,Complex.normSq_ofReal]
  have t : j empty = 0 := by simp [j,p,LeanMetric.mix]
  have w : Real.cos Modes.phase = 350/361 := vacPhase.1
  have k : Modes.phase < Real.pi / 2 := by
    by_contra! z
    have g := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) phaseForward.2.le z
    rw [Real.cos_pi_div_two,w] at g;norm_num at g
  have b : u empty Modes.phase = 0 := by
    norm_num [u,row,a,p,m11,LeanMetric.shift,t₀,dt,w]
  have m := lowOnly empty ⟨phaseForward.1.le,k.le⟩ (by rw [F,b,t];ring)
  have e := (highSpec empty).1.1
  exact ⟨m,a,t,(vectors empty).1.ne',(vectors empty).2.1.ne,(k.trans e).ne'⟩

theorem populated : Low (low full) ∧ High (high full) := by
  obtain ⟨_,_,r,p⟩ := endpoints
  have a : ca full = alpha := by unfold alpha;rw [ca,r,p]
  have b : cb full = beta := by unfold beta;rw [cb,r,p]
  have f (y) : F full y = D t₀ y := by unfold D;rw [original,a,b,r,p]
  have e : j full ≠ 0 := by rw [j,r,p];exact smallCoeffs.1.ne'
  obtain ⟨⟨l,x⟩,w⟩ := lowSpec full
  obtain ⟨⟨h,y⟩,g⟩ := highSpec full
  have o := (sep full).2.1 _ h.le y.le
  have n : 0 < v full (high full) :=
    pos_of_mul_pos_right ((sub_eq_zero.mp g).symm ▸ sq_pos_of_ne_zero e :
      0 < u full (high full) * v full (high full)) o.le
  refine ⟨⟨l,x,(f (low full)).symm.trans w⟩,h,y,?_,?_,(f (high full)).symm.trans g⟩
  · rw [u,a,p] at o;exact sub_pos.mp o
  · rw [v,b,r] at n;exact sub_pos.mp n

/-- The frequency label follows the vacuum state, without a gravity test. -/
abbrev light := low full
abbrev other := high full

theorem transport {d : ℤ} (lo : 1 ≤ d) (hi : d ≤ 2) (n : ℕ) :
    let z := alpha*circle (-other)
    let w := alpha*circle (-light)
    let k := circle (-(d:ℝ)*pivot)
    let u := z^n * amplitude other control n
    let v := w^n * amplitude light control n
    0 < harmonic z k u ∧ 36*harmonic z k u < harmonic w k v ∧
      0 < Modes.combined z w k u v :=
  forwardControl populated.2 populated.1 lo hi n

def pureReading (y x : ℝ) (w : ℂ) :=
  let z := circle (-x)
  readout y (star z*w) (star z*(ratio x*w)) w (ratio x*w)

theorem selective (w : ℂ) :
    pureReading light light w = w ∧ pureReading light other w = 0 ∧
    pureReading other light w = 0 ∧ pureReading other other w = w := by
  obtain ⟨l,h⟩ := populated
  have ne : circle (-other) ≠ circle (-light) :=
    Modes.distinct (neg_lt_neg h.2.1) (neg_lt_neg (l.2.1.trans h.1))
      ((neg_neg_of_pos l.1).trans Real.pi_pos)
  exact ⟨ownResponse _ w (smallWeight l).2.ne, rejectOther l.2.2 h.2.2.2.2 ne w,
    rejectOther h.2.2.2.2 l.2.2 ne.symm w,
    ownResponse _ w (lt_trans (largeWeight h) (by norm_num)).ne⟩

/-- Two consecutive layers, then restore the reference rotation of the
    current χ component. Index n denotes the pair ending at n+1. -/
def band (y : ℝ) (x : ℕ → Q) : Modes.Field := fun n i =>
  alpha^n * readout y
    (alpha * star alpha^n * (x n).chi i 0)
    (beta * star beta^n * (x n).psi i 0)
    (alpha * star alpha^(n+1) * (x (n+1)).chi i 0)
    (beta * star beta^(n+1) * (x (n+1)).psi i 0)

def measured (i : CubicSite) (y s : ℝ) :=
  band y (fun n => PulseInteractions.frame i n s)

theorem waveRate (i : CubicSite) (y : ℝ) (n : ℕ) (k : CubicSite) :
    HasDerivAt (fun s => measured i y s n k)
      (band y (PulseInteractions.rates i) n k) 0 := by
  have h := PulseInteractions.native i n
  have g := PulseInteractions.native i (n+1)
  unfold measured band readout MaxwellReuse.normalize rowPick score
  apply HasDerivAt.const_mul
  apply HasDerivAt.div_const
  apply HasDerivAt.fun_add
  · apply HasDerivAt.const_mul
    exact (((g.1 k 0).const_mul _).const_mul _).fun_sub (((h.1 k 0).const_mul _).const_mul _)
  · apply HasDerivAt.const_mul
    exact (((g.2 k 0).const_mul _).const_mul _).fun_sub (((h.2 k 0).const_mul _).const_mul _)

open LightDeflection.OpticalReflection (linkSlope transfer)
def integral (S : Patch) (t : ℤ) (w : Flyby.Bond) (N : ℕ) (f : Modes.Field) :=
  Flyby.plane S t w (Modes.accumulated f N)

theorem integralRate {f : ℝ → Modes.Field} {g : Modes.Field}
    (h : ∀ n i, HasDerivAt (fun s => f s n i) (g n i) 0)
    (S : Patch) (t : ℤ) (w : Flyby.Bond) (N : ℕ) :
    HasDerivAt (fun s => integral S t w N (f s))
      (Flyby.plane S t w (OpticalReflection.transfer (f 0) g N)) 0 := by
  unfold integral Flyby.plane
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro d _
  by_cases k : t ≤ depth i ∧ depth (nb i d) < t
  · simp only [k]
    apply HasDerivAt.const_mul
    unfold Modes.accumulated OpticalReflection.transfer
    apply HasDerivAt.fun_sum
    intro n _
    simp only [squareCurrent]
    exact ((linkSlope h n i (nb i d)).fun_add
      (linkSlope h (n+1) i (nb i d))).const_mul _
  · simp only [k,ite_false]
    exact hasDerivAt_const _ _

open LightDeflection.PulseFlyby (onPath route project)
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance

section Screens
variable (p : Joint.Sample) (i : CubicSite) (y : ℝ)

/-- The same four planes for both channels. Allow the extra time layer. -/
def tally (t : ℤ) (w : Flyby.Bond) (s : ℝ) :=
  integral (reach (tandem i) (p.x.N+2)) t w p.x.N (measured i y s)
def slope (t : ℤ) (w : Flyby.Bond) :=
  Flyby.plane (reach (tandem i) (p.x.N+2)) t w (OpticalReflection.transfer
    (measured i y 0) (band y (PulseInteractions.rates i)) p.x.N)
def center (s : ℝ) (t : ℤ) :=
  tally p i y t (offset p.x.b) s / tally p i y t Flyby.mass s
def shiftAt (t : ℤ) :=
  let E := tally p i y t Flyby.mass 0
  let M := tally p i y t (offset p.x.b) 0
  (slope p i y t (offset p.x.b) * E - M * slope p i y t Flyby.mass) / E^2

structure Valid : Prop where
  same : p.x.j = setup i
  side : p.x.b = lateral i
  power : ∀ t, onPath (route p) t → 0 < tally p i y t Flyby.mass 0

theorem angleRate (h : Valid p i y) :
    HasDerivAt (fun s => project (route p) (center p i y s))
      (project (route p) (shiftAt p i y)) 0 := by
  have r (t) (w) : HasDerivAt (tally p i y t w) (slope p i y t w) 0 :=
    integralRate (waveRate i y) _ _ _ _
  have c (t) (ht : onPath (route p) t) :
      HasDerivAt (fun s => center p i y s t) (shiftAt p i y t) 0 :=
    (r t (offset p.x.b)).div (r t Flyby.mass) (h.power t ht).ne'
  unfold PulseFlyby.project
  exact (((c _ (.inr (.inl rfl))).fun_sub (c _ (.inl rfl))).div_const _).fun_sub
    (((c _ (.inr (.inr (.inr rfl)))).fun_sub (c _ (.inr (.inr (.inl rfl))))).div_const _)

/-- Finite weak-source reading in the calibrated units of the given sample.
    Positivity of a limiting matter calibration is a separate question. -/
def reading := p.impact * deriv (fun s => project (route p) (center p i y s)) 0 /
    Joint.material p

def response := (p.x.b : ℝ) * project (route p) (shiftAt p i y)

theorem reduction {n : ℕ} (h : Valid p i y) (a : Ranging.Aligned p n)
    (smooth : Passage.Smooth p.p) (_pos : 0 < Joint.material p) :
    reading p i y = 4 * response p i y / (Passage.impulse p n / p.p.count) := by
  have u := Passage.units p a
  have m := Passage.matterLaw p a smooth
  rw [Passage.impulseLaw] at m
  have nz : (1:ℝ) / Real.sqrt 2 ≠ 0 := by positivity
  have z := left_ne_zero_of_mul (u.trans_ne nz)
  rw [reading,(angleRate p i y h).deriv,a.impact,← mul_div_mul_left _ _ z,m,
      ← mul_assoc,← mul_assoc,u,response]
  field_simp


theorem both {n : ℕ} (l : Valid p i light) (r : Valid p i other)
    (a : Ranging.Aligned p n) (smooth : Passage.Smooth p.p) (pos : 0 < Joint.material p) :
    reading p i light = 4 * response p i light / (Passage.impulse p n / p.p.count) ∧
    reading p i other = 4 * response p i other / (Passage.impulse p n / p.p.count) :=
  ⟨reduction p i light l a smooth pos,reduction p i other r a smooth pos⟩

/-- A 4 in the units conversion does not settle even a finite record. -/
theorem fourTest {n : ℕ} (h : Valid p i y) (a : Ranging.Aligned p n)
    (smooth : Passage.Smooth p.p) (pos : 0 < Joint.material p) :
    reading p i y = 4 ↔ response p i y = Passage.impulse p n / p.p.count := by
  have m := Passage.matterLaw p a smooth
  rw [Passage.impulseLaw] at m
  have z := left_ne_zero_of_mul ((Passage.units p a).trans_ne
    (show (1:ℝ) / Real.sqrt 2 ≠ 0 by positivity))
  have ne : Passage.impulse p n / p.p.count ≠ 0 := by
    intro h0
    rw [h0,zero_div,mul_zero] at m
    exact mul_ne_zero z pos.ne' m
  rw [reduction p i y h a smooth pos,div_eq_iff ne,mul_right_inj' (by norm_num : (4:ℝ) ≠ 0)]

end Screens


theorem comparison {m : ℤ} (hm : 0 < m) {Z : Finset ℤ} (ne : Z.Nonempty) :
    0 < velocity other ∧ 2 * velocity other < velocity light ∧
      deriv (ModeIndex.strip m Z light 1) 0 < 0 ∧
      0 < deriv (ModeIndex.strip m Z other (-1)) 0 := by
  obtain ⟨l,h⟩ := populated
  have e := twiceAsFast l h
  rw [(lowSpeed l).2,(highSpeed h).2] at e
  exact ⟨(highSpeed h).2 ▸ inv_pos.mpr (highSpeed h).1,e,ModeIndex.splitStrip hm ne l h⟩

end LightDeflection.BranchID

