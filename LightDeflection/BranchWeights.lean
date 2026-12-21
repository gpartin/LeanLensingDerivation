import LightDeflection.LaunchTransfer
noncomputable section
namespace LightDeflection.MaxwellReuse
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.PulseSpeed

abbrev rowA (y : ℝ) := PulseSpeed.a y - t₀ * PulseSpeed.A
abbrev rowB (y : ℝ) := PulseSpeed.b y - t₀ * PulseSpeed.B
abbrev mix0 := t₀*PulseSpeed.M
def ratio (y : ℝ) := -rowA y / mix0
def Low (y : ℝ) := 0 < y ∧ y < Real.pi/2 ∧ D t₀ y = 0

theorem smallCoeffs : 0 < mix0 ∧ mix0 < 0.025 ∧ 0 < t₀*PulseSpeed.B ∧
    0 < t₀*PulseSpeed.A ∧ t₀*PulseSpeed.A < 0.08 := by
  obtain ⟨r,u,p,v,_⟩ := reference_data
  have z := mul_lt_mul_of_pos_right u p
  unfold mix0 PulseSpeed.M PulseSpeed.A PulseSpeed.B m11 m22 LeanMetric.mix t₀ dt
  exact ⟨by positivity, by linarith, by positivity, by positivity, by nlinarith⟩

theorem lowExists : ∃ y, Low y := by
  have cont : Continuous (D t₀) := by unfold D det LeanMetric.shift; fun_prop
  have z : 0 < D t₀ 0 := by
    rw [quad]
    simp only [P,PulseSpeed.a,PulseSpeed.b,LeanMetric.shift,neg_zero,Real.sin_zero,Real.cos_zero]
    have p : 0 < t₀ := by norm_num [t₀,dt]
    nlinarith only [mul_pos coeff.2.1 (sq_pos_of_pos p)]
  obtain ⟨_,_,b,_,a⟩ := smallCoeffs
  have top : D t₀ (Real.pi/2) < 0 := by
    have r : 0 < rowA (Real.pi/2) := by
      simp [rowA,PulseSpeed.a,LeanMetric.shift]
      linarith only [alphaBounds.1,alphaBounds.2.2.2,a]
    have s : rowB (Real.pi/2) < 0 := by
      simp [rowB,PulseSpeed.b,LeanMetric.shift]
      linarith only [betaBounds.1,betaBounds.2,b]
    exact sub_neg.mpr ((mul_neg_of_pos_of_neg r s).trans_le (sq_nonneg mix0))
  obtain ⟨y,⟨u,v⟩,e⟩ := intermediate_value_Ioo' (by positivity : (0:ℝ) ≤ Real.pi/2)
    cont.continuousOn (show (0:ℝ) ∈ Set.Ioo _ _ from ⟨top,z⟩)
  exact ⟨y,u,v,e⟩

theorem highRatio {y : ℝ} (h : High y) : ratio y < -40 := by
  have u : 1 < rowA y := by
    simp only [rowA,PulseSpeed.a,LeanMetric.shift,Real.sin_neg,Real.cos_neg]
    have i : 0 < alpha.im := reference_rotors.2.2.2.1
    linarith only [alphaBounds.1,alphaBounds.2.2.2,smallCoeffs.2.2.2.2,
      mul_lt_mul_of_pos_left (highCos h) (show 0 < alpha.re by linarith [alphaBounds.1]),
      mul_le_mul_of_nonneg_left (Real.sin_le_one y) i.le]
  rw [ratio,div_lt_iff₀ smallCoeffs.1]
  linarith only [u,smallCoeffs.2.1]

theorem lowRatio {y : ℝ} (h : Low y) : 0 < ratio y ∧ ratio y < 0.25 := by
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
  have b : rowB y < -0.1 := by
    simp only [rowB,PulseSpeed.b,LeanMetric.shift,Real.sin_neg,Real.cos_neg]
    linarith only [smallCoeffs.2.2.1,mul_lt_mul_of_pos_right betaBounds.2 v,
      mul_le_mul_of_nonneg_right betaBounds.1.le (sub_nonneg.mpr (Real.cos_le_one y)),p,k]
  have g : ratio y * rowB y = -mix0 := by
    have eq : rowA y * rowB y - mix0^2 = 0 := h.2.2
    have c := smallCoeffs.1
    rw [ratio,div_mul_eq_mul_div,div_eq_iff c.ne']
    linear_combination -eq
  have r : 0 < ratio y := pos_of_mul_neg_left (g.trans_lt (neg_neg_of_pos smallCoeffs.1))
    (by linarith : rowB y ≤ 0)
  exact ⟨r,by linarith only [g,smallCoeffs.2.1,mul_lt_mul_of_pos_left b r]⟩

def speedWeight (y : ℝ) :=
  (alpha*circle (-y)).im + (ratio y)^2*(beta*circle (-y)).im

theorem largeWeight {y : ℝ} (h : High y) : speedWeight y < -320 := by
  have e := visibleNegative (L:=22) (by norm_num) (by norm_num)
    (by linarith [h.1,Real.pi_pos] : 0 < y) h.2.1 h.2.2.2.2
  have a := negativeBranch e (neg_lt_neg h.2.1) (by linarith [h.1,Real.pi_pos])
  have b : (beta*circle (-y)).im < -0.2 := by
    simp only [Complex.mul_im,circle,Real.sin_neg,Real.cos_neg]
    have r : 0 < beta.re := by linarith [reference_rotors.2.2.2.2.1]
    have s := Real.sin_pos_of_pos_of_lt_pi (by linarith [h.1,Real.pi_pos]) h.2.1
    linarith only [mul_pos r s,betaBounds.2,
      mul_lt_mul_of_pos_left (highCos h) reference_rotors.2.2.2.2.2.1]
  have sq : 1600 < (ratio y)^2 := by nlinarith only [highRatio h]
  unfold speedWeight
  linarith only [a,sq,mul_lt_mul_of_pos_left b (by linarith : 0 < (ratio y)^2)]

theorem lowIm {y : ℝ} (h : Low y) : (alpha*circle (-y)).im < -0.36 := by
  have e := visibleNegative (L:=22) (by norm_num) (by norm_num) h.1 (by linarith [h.2.1,Real.pi_pos]) h.2.2
  have a := negativeBranch e (by linarith [h.2.1,Real.pi_pos]) (neg_neg_of_pos h.1)
  have k : (alpha*circle (-y)).im < -0.36 := by
    have p := (labGap (L:=22) (by norm_num) (by norm_num) (root e.1))
    have b : 0 < (alpha*circle (-y)).re := by
      simp only [Complex.mul_re,circle,Real.sin_neg,Real.cos_neg]
      have c := Real.cos_pos_of_mem_Ioo (x:=y) ⟨by linarith [h.1,Real.pi_pos],h.2.1⟩
      have s := Real.sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2.1,Real.pi_pos])
      linarith only [mul_pos (lt_trans (by norm_num : (0:ℝ)<0.92) alphaBounds.1) c,
        mul_pos reference_rotors.2.2.2.1 s]
    have v := p.1
    rw [Complex.normSq_apply] at v
    nlinarith only [v,a,b,p.2,alphaBounds.2.1]
  exact k

theorem smallWeight {y : ℝ} (h : Low y) : -2 < speedWeight y ∧ speedWeight y < 0 := by
  have bound (c : ℂ) (u : unit c) : -1 ≤ (c*circle (-y)).im ∧ (c*circle (-y)).im ≤ 1 := by
    have e : Complex.normSq (c*circle (-y)) = 1 := by
      rw [map_mul,norm_unit u,norm_unit (unit_circle _),one_mul]
    rw [Complex.normSq_apply] at e
    constructor <;> nlinarith [sq_nonneg (c*circle (-y)).re]
  have k := lowIm h
  obtain ⟨c,d⟩ := bound beta reference_rotors.2.1
  have t : (ratio y)^2 < 0.0625 := by nlinarith [(lowRatio h).1,(lowRatio h).2]
  unfold speedWeight
  constructor
  · linarith only [t,(bound alpha reference_rotors.1).1,mul_le_mul_of_nonneg_left c (sq_nonneg (ratio y))]
  · linarith only [k,t,mul_le_mul_of_nonneg_left d (sq_nonneg (ratio y))]

end LightDeflection.MaxwellReuse
