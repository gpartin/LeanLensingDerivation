import LightDeflection.PeakLoc
noncomputable section
namespace LightDeflection.EntranceTiming
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic hiding ratio
open LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes hiding A B
open LightDeflection.PulseSpeed
open LightDeflection.MaxwellReuse
open LightDeflection.PulseComparison
set_option maxHeartbeats 700000


abbrev couplingAt (t : ℝ) := t*PulseSpeed.M
abbrev leftRow (t y : ℝ) := a y - t*PulseSpeed.A
abbrev rightRow (t y : ℝ) := b y - t*PulseSpeed.B
def mixRatio (t y : ℝ) := -leftRow t y / couplingAt t
def stiffnessAt (r : ℝ) := PulseSpeed.A - 2*PulseSpeed.M*r + PulseSpeed.B*r^2
def weightAt (r y : ℝ) :=
  (alpha*circle (-y)).im + r^2*(beta*circle (-y)).im

theorem atLaunch (y : ℝ) :
    stiffnessAt (mixRatio t₀ y) = PulseComparison.stiffness y ∧
    weightAt (mixRatio t₀ y) y = speedWeight y := ⟨rfl,rfl⟩

theorem rows {t y : ℝ} (ht : 0 < t) (h : D t y = 0) :
    rightRow t y ≠ 0 ∧ couplingAt t = -mixRatio t y * rightRow t y ∧
    leftRow t y = mixRatio t y ^ 2 * rightRow t y := by
  have e : leftRow t y * rightRow t y - (couplingAt t)^2 = 0 := h
  have m : 0 < couplingAt t := mul_pos ht coeff.2.2.2
  have g : couplingAt t = -mixRatio t y * rightRow t y := by
    rw [mixRatio,neg_div,neg_neg,div_mul_eq_mul_div,eq_div_iff m.ne']
    linear_combination -e
  refine ⟨fun z => m.ne' (by rw [g,z,mul_zero]),g,?_⟩
  have f : leftRow t y = -mixRatio t y*couplingAt t := by
    rw [mixRatio,neg_div,neg_neg,div_mul_cancel₀ _ m.ne']
  linear_combination f - mixRatio t y*g

theorem stiffnessBounds (r : ℝ) : 1 ≤ stiffnessAt r ∧ stiffnessAt r ≤ 2*(1+r^2) := by
  have s : stiffnessAt r = 1 + (pop0-radius0*r)^2/361 := by
    unfold stiffnessAt PulseSpeed.A PulseSpeed.B PulseSpeed.M m11 m22 LeanMetric.mix
    ring
  obtain ⟨a,b,c,d,_⟩ := reference_data
  have p : pop0^2+radius0^2 ≤ 361 := by nlinarith
  rw [s]
  refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
  linarith only [sq_nonneg (pop0*r+radius0),sq_nonneg r,
    mul_le_mul_of_nonneg_right p (show 0 ≤ 1+r^2 by positivity)]

theorem lowerMix {t y : ℝ} (ht : 0 < t) (small : t ≤ t₀)
    (h : D t y = 0) (u : 0 < Real.cos y) (v : 0 < Real.sin y)
    (a0 : 0 < a y) : (mixRatio t y)^2 < 0.0625 := by
  have wt := mul_pos ht coeff.2.1
  have m : 0 < couplingAt t := mul_pos ht coeff.2.2.2
  have ub : couplingAt t < 0.025 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right small coeff.2.2.2.le) smallCoeffs.2.1
  have a := a0
  simp only [PulseSpeed.a,LeanMetric.shift,Real.sin_neg,Real.cos_neg] at a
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
  have b : rightRow t y < -0.1 := by
    simp only [rightRow,PulseSpeed.b,LeanMetric.shift,Real.sin_neg,Real.cos_neg]
    linarith only [wt,mul_lt_mul_of_pos_right betaBounds.2 v,
      mul_le_mul_of_nonneg_right betaBounds.1.le (sub_nonneg.mpr (Real.cos_le_one y)),p,k]
  have g : mixRatio t y * rightRow t y = -couplingAt t := by
    linear_combination (rows ht h).2.1
  have r : 0 < mixRatio t y := pos_of_mul_neg_left (g.trans_lt (neg_neg_of_pos m))
    (by linarith : rightRow t y ≤ 0)
  have w : mixRatio t y < 0.25 := by linarith only [g,ub,mul_lt_mul_of_pos_left b r]
  nlinarith only [r,w]

theorem forwardWeight {L y : ℝ} (lo : 0 < L) (hi : L ≤ 22) (hy : 0 < y)
    (yp : y < Real.pi) (h : shell L (-y)) :
    let r := mixRatio (dt^2*L) y
    0.25*(1+r^2) < -weightAt r y := by
  intro r
  have cap : L ≤ 96 := by linarith
  have e := visibleNegative lo cap hy yp h
  have v := Real.sin_pos_of_pos_of_lt_pi hy yp
  by_cases u : 0 < Real.cos y
  · have n := negativeBranch e (neg_lt_neg yp) (neg_neg_of_pos hy)
    have re : 0 < (alpha*circle (-y)).re := by
      simp only [Complex.mul_re,circle,Real.sin_neg,Real.cos_neg]
      linarith only [mul_pos (lt_trans (by norm_num : (0:ℝ)<0.92) alphaBounds.1) u,
        mul_pos reference_rotors.2.2.2.1 v]
    have k : (alpha*circle (-y)).im < -0.36 := by
      have p := labGap lo cap (root h)
      have z := p.1
      rw [Complex.normSq_apply] at z
      nlinarith only [z,n,re,p.2,alphaBounds.2.1]
    have m : r^2 < 0.0625 := lowerMix (bounds lo cap).1
      (mul_le_mul_of_nonneg_left hi (sq_nonneg dt)) h u v (shiftPositive e)
    unfold weightAt
    linarith only [m,k,mul_le_mul_of_nonneg_left (imRange beta reference_rotors.2.1 y).2 (sq_nonneg r)]
  · have s : 1 ≤ Real.sin y - Real.cos y := by
      nlinarith [Real.sin_sq_add_cos_sq y,mul_nonpos_of_nonneg_of_nonpos v.le (le_of_not_gt u)]
    have neg (c : ℂ) (p : 0.3 ≤ c.re) (q : 0.3 ≤ c.im) :
        (c * circle (-y)).im ≤ -0.3 := by
      simp only [Complex.mul_im,circle,Real.sin_neg,Real.cos_neg]
      linarith only [s,mul_le_mul_of_nonneg_right p v.le,
        mul_le_mul_of_nonpos_right q (le_of_not_gt u)]
    have g := neg alpha (by linarith [alphaBounds.1]) (by linarith [alphaBounds.2.2.1])
    have i := neg beta (by linarith [reference_rotors.2.2.2.2.1]) (by linarith [betaBounds.2])
    unfold weightAt
    linarith only [g,mul_le_mul_of_nonneg_left i (sq_nonneg r),sq_nonneg r]

end LightDeflection.EntranceTiming
