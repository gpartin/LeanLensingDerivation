import LightDeflection.Readout
import LightDeflection.Point

/-! Compare weak deflection at a fixed clock calibration. The ambient
balance selects the reference point. Only the exterior constraint is
differentiated along the path. -/
noncomputable section
namespace LightDeflection.OpticalBound
open LeanMetric LeanMetric.Regulation LeanMetric.Interval LeanMetric.Ranging Filter Topology

/-- The prepared population keeps the eigenvalue gap large relative to
the local exterior slope, independently of the chosen reference radius. -/
theorem gap {x z f : ℝ} (hx : 0 < x) (hz : 0 < z) (hp : prepared x z)
    (hf : 1 < f) (h : shell x z f = 0) :
    3*x*(15*(x-1)^4) < 2*f-1-x-z := by
  let k := 15*(x-1)^4
  have hk : 0 ≤ k := by unfold k; positivity
  have eq : 3*z*(1-k) = 2*k*x + (2/5)*k*(1-x) := by
    unfold k
    unfold prepared at hp
    linear_combination 2*hp
  have eq' : 3*z*(1-k) = (2/5)*k*(1+4*x) := by linarith only [eq]
  have xk : 0 < 1-k := by
    by_contra! bad
    have hk' : 0 < k := by linarith
    have pos : 0 < (2/5)*k*(1+4*x) := by positivity
    linarith only [pos,eq',mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 3*z) bad]
  have bound : 9*x*k^2 < 4*z := by
    have v := mul_le_mul_of_nonneg_left (show k*(1-k) ≤ 1/4 by nlinarith [sq_nonneg (k-1/2)])
      (show 0 ≤ z by positivity)
    have e := congrArg (fun t : ℝ => t*k) eq'
    have small : x < 2 := by
      by_contra! bad
      have high := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1)
        (show 1 ≤ x-1 by linarith) 4
      unfold k at xk
      linarith
    linarith only [e,v,hz,mul_le_mul_of_nonneg_right small.le (sq_nonneg k),sq_nonneg k]
  have fp : 0 < f := by linarith
  have fx : x < f := by
    apply sub_pos.mp
    exact pos_of_mul_pos_right (by unfold shell at h; linarith only [h,mul_pos hz fp])
      (sub_pos.mpr hf).le
  have sep : 0 < 2*f-1-x-z := by
    apply pos_of_mul_pos_right _ fp.le
    unfold shell at h
    nlinarith only [h,fx,mul_pos fp (sub_pos.mpr hf)]
  have id : (2*f-1-x-z)^2 = (1-x+z)^2 + 4*x*z := by
    unfold shell at h
    linear_combination 4*h
  change 3*x*k < _
  nlinarith only [id,sq_nonneg (1-x+z),mul_lt_mul_of_pos_left bound hx,
    sep,mul_nonneg hx.le hk]

/-- Dimensionless index slopes for the two squared speeds f and x/f. -/
theorem slopes {x z f g : ℝ} (hx : 0 < x) (hz : 0 < z) (hp : prepared x z)
    (hf : 1 < f) (h : shell x z f = 0)
    (dg : (2*f-1-x-z)*g = f-1-15*(x-1)^4*f) :
    -(1/3) < x*g/f ∧ x*g/f < 1 := by
  have fp : 0 < f := by linarith
  have gap' := gap hx hz hp hf h
  have sep : 0 < 2*f-1-x-z := lt_of_le_of_lt (by positivity) gap'
  have fx : x < f := by
    apply sub_pos.mp
    exact pos_of_mul_pos_right (by unfold shell at h; linarith only [h,mul_pos hz fp])
      (sub_pos.mpr hf).le
  constructor
  · rw [lt_div_iff₀ fp,← mul_lt_mul_iff_right₀ sep]
    linarith only [mul_lt_mul_of_pos_right gap' fp,congrArg (x * ·) dg,
      mul_pos hx (sub_pos.mpr hf)]
  · rw [div_lt_iff₀ fp,← mul_lt_mul_iff_right₀ sep]
    unfold shell at h
    linarith only [h,congrArg (x * ·) dg,mul_pos fp (sub_pos.mpr fx),
      show 0 ≤ x*(15*(x-1)^4)*f by positivity]

/-- Along one exterior, the population changes with the regulator. -/
def branch (a y : ℝ) := fast y (exterior a y)

theorem branchLaw {a x : ℝ} (hz : 0 < exterior a x) :
    DifferentiableAt ℝ (branch a) x ∧
    ∀ᶠ y in 𝓝 x, shell y (exterior a y) (branch a y) = 0 := by
  have hd : DifferentiableAt ℝ (fun y => disc y (exterior a y)) x := by
    unfold disc exterior
    fun_prop
  have ht : DifferentiableAt ℝ (fun y => 1+y+exterior a y) x := by
    unfold exterior
    fun_prop
  refine ⟨(ht.add (hd.sqrt (discriminant hz).ne')).div_const 2,?_⟩
  have hc : ContinuousAt (exterior a) x := by unfold exterior; fun_prop
  filter_upwards [hc.eventually (lt_mem_nhds hz)] with y hy
  exact (fast_law hy).2

/-- Logarithmic speed-squared response to x. -/
def rate (f : ℝ → ℝ) (x : ℝ) := x * deriv f x / f x

theorem reciprocalRate {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hs : DifferentiableAt ℝ f x) (p : 0 < f x) :
    rate (fun y => y / f y) x = 1 - rate f x := by
  unfold rate
  have d := ((hasDerivAt_id' x).div hs.hasDerivAt p.ne').deriv
  change deriv (fun y => y / f y) x = _ at d
  rw [d]
  field_simp

/-- First-order signed coefficient for a normalized mixture of the two modes. -/
def mix (a x w : ℝ) :=
  (1-w)*(-2*rate (branch a) x) + w*(-2*rate (fun y => y/branch a y) x)

/-- No reference point satisfying the rotating balance can reach −4
with any nonnegative normalized weights in the two-mode optical model. -/
theorem family {a x w : ℝ} (hx : 0 < x) (hz : 0 < exterior a x)
    (hp : prepared x (exterior a x)) (hw : 0 ≤ w) (hu : w ≤ 1) :
    -(8/3) < mix a x w ∧ mix a x w < 2 := by
  obtain ⟨diff,eq⟩ := branchLaw hz
  have hf : 1 < branch a x := (fast_law hz).1
  have h := slopes hx hz hp hf eq.self_of_nhds (Ranging.derivative diff.hasDerivAt eq)
  change -(1/3) < rate (branch a) x ∧ rate (branch a) x < 1 at h
  unfold mix
  rw [reciprocalRate hx diff (by linarith)]
  let t := rate (branch a) x
  have between : min t (1-t) ≤ (1-w)*t+w*(1-t) ∧
      (1-w)*t+w*(1-t) ≤ max t (1-t) := by
    rcases le_total t (1-t) with e|e
    · rw [min_eq_left e,max_eq_right e]
      constructor <;> nlinarith
    · rw [min_eq_right e,max_eq_left e]
      constructor <;> nlinarith
  have lo : -1 < min t (1-t) := lt_min (by unfold t; linarith [h.1]) (by unfold t; linarith [h.2])
  have hi : max t (1-t) < 4/3 := max_lt (by unfold t; linarith [h.2]) (by unfold t; linarith [h.1])
  unfold t at *
  constructor <;> linarith only [lo.trans_le between.1,between.2.trans_lt hi]

/-- Reuse the phase integral to give the observable distant slope.
The clock-normalized strength m and the impact b are positive. -/
theorem farFamily {a x w m b : ℝ} (hx : 0 < x) (hz : 0 < exterior a x)
    (hp : prepared x (exterior a x)) (hw : 0 ≤ w) (hu : w ≤ 1)
    (hm : 0 < m) (hb : 0 < b) :
    let r := rate (branch a) x
    let t := rate (fun y => y/branch a y) x
    let read := fun L s => (1-w)*angle r m b L s + w*angle t m b L s
    Tendsto (fun L => deriv (read L) 0) atTop (𝓝 (mix a x w * (m/b))) ∧
    (-4)*(m/b) < mix a x w * (m/b) := by
  intro r t read
  have h := ((distant r m b).const_mul (1-w)).add ((distant t m b).const_mul w)
  have e : (1-w)*(-(2*r*m/b)) + w*(-(2*t*m/b)) = mix a x w * (m/b) := by
    unfold mix r t
    ring
  rw [e] at h
  refine ⟨h.congr' ?_,mul_lt_mul_of_pos_right (by linarith [(family hx hz hp hw hu).1])
    (div_pos hm hb)⟩
  filter_upwards with L
  have d := (((angleRate r m b L).const_mul (1-w)).add ((angleRate t m b L).const_mul w)).deriv
  rw [(angleRate r m b L).deriv,(angleRate t m b L).deriv]
  exact d.symm

/-- For the gravity reference even a differentiable source-dependent
response function leaves a strictly positive discrepancy from −4. -/
theorem pinnedGap {b : ℝ} (hb : 0 < b) (w : ℝ → ℝ) (hw : DifferentiableAt ℝ w 0)
    (h₀ : 0 ≤ w 0) (h₁ : w 0 ≤ 1) :
    Tendsto (fun L => deriv (angularMean w mu b L) 0 - (-4)*(mu/b))
      atTop (𝓝 ((combined (w 0)+4)*(mu/b))) ∧
    1.97024*(mu/b) < (combined (w 0)+4)*(mu/b) := by
  constructor
  · have h := (meanDistant w hw mu b).sub_const ((-4)*(mu/b))
    rwa [show combined (w 0)*(mu/b)-(-4)*(mu/b) =
      (combined (w 0)+4)*(mu/b) by ring] at h
  · exact mul_lt_mul_of_pos_right (by linarith [(endpoints _ h₀ h₁).1]) (div_pos mu_pos hb)

/-- A hypothetical response with Einstein's slope would have to
assign more than the entire forward signal to the slow branch. -/
theorem impossibleShare (w : ℝ) (target : combined w = -4) : 1.95 < w ∧ w < 1.96 := by
  unfold combined innerEta at target
  have k : 0 < 2+2*(-2*eta) := by linarith [coefficient.1]
  constructor
  · apply lt_of_mul_lt_mul_right _ k.le
    linarith only [target,coefficient.1,coefficient.2]
  · apply lt_of_mul_lt_mul_right _ k.le
    linarith only [target,coefficient.1,coefficient.2]

end LightDeflection.OpticalBound
