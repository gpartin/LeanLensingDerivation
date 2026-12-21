import LightDeflection.ApertureTail
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Aperture
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
variable {r : Run} {t b : ℤ}

private theorem armTail (sym : reflected b r.A = r.A) (x : PassageRight r t b) (N : ℕ) :
    Summable (fun n => increments (forwardRate r t (offset b)) (n+N)) ∧
    (∑' n, increments (forwardRate r t (offset b)) (n+N)) =
      totalRate r t (offset b) - forwardRate r t (offset b) N := by
  have h := (completeRight (PassageRight.zeroMoment (t:=t) sym)
    (directionStart r t (offset b)) x.arm (forwardRight r t (offset b))).2.2
  have sm := x.arm.1.of_norm_bounded h
  refine ⟨(summable_nat_add_iff N).mpr sm, ?_⟩
  unfold totalRate
  rw [← sm.sum_add_tsum_nat_add N]
  have cut : (∑ n ∈ Finset.range N, increments (forwardRate r t (offset b)) n) =
      forwardRate r t (offset b) N := by
    simp only [increments,Finset.sum_range_sub,rateStart,sub_zero]
  rw [cut,add_sub_cancel_left]

variable (x : PassageRight r 2 b) (y : PassageRight r 4 b)

/-- Weight by final positive powers. No division by a finite contrast. -/
def signedGain (n : ℕ) : ℝ :=
  forwardRate r 2 (offset b) n * y.power - forwardRate r 4 (offset b) n * x.power

theorem signedTest (sym : reflected b r.A = r.A) (N : ℕ) :
    (x.whole sym).response (y.whole sym) 2 < 0 ↔
      -signedGain x y N < ∑' j, increments (signedGain x y) (j+N) := by
  obtain ⟨a,ha⟩ := armTail sym x N
  obtain ⟨c,hc⟩ := armTail sym y N
  have e : (fun j => increments (signedGain x y) (j+N)) = fun j =>
      increments (forwardRate r 2 (offset b)) (j+N)*y.power -
      increments (forwardRate r 4 (offset b)) (j+N)*x.power := by
    funext j
    unfold increments signedGain
    ring
  rw [e, (a.mul_right y.power).tsum_sub (c.mul_right x.power), tsum_mul_right, tsum_mul_right,
    ha, hc]
  simp only [Reading.response,Reading.gain,PassageRight.whole,completion,sub_self,tsum_zero,
    add_zero,signedGain]
  rw [div_lt_iff₀ (by norm_num : (0:ℝ)<2), zero_mul, sub_neg,
    div_lt_div_iff₀ y.positive x.positive]
  constructor <;> intro h <;> linarith only [h]

end LightDeflection.Dynamic.Flyby.Aperture
