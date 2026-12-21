import LightDeflection.RecordBounds
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

theorem sqCap {u : ℂ} {r : ℝ} (h : ‖u‖ ≤ r) : Complex.normSq u ≤ r^2 := by
  rw [Complex.normSq_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg u) h 2

theorem componentCap {x y : ℂ} (h : Complex.normSq x ≤ Complex.normSq y) :
    ‖x‖ ≤ ‖y‖ := by
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg x,norm_nonneg y]

theorem splitCross (u w p : ℂ) :
    Complex.normSq (u + star p*w/361) =
      Complex.normSq u + (Complex.normSq (p*u) + Complex.normSq w -
        Complex.normSq (p*u-w))/361 + Complex.normSq (star p*w/361) := by
  simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

theorem turnCross (u w p : ℂ) :
    dotR (u + star p*w/361) u = Complex.normSq u +
      (Complex.normSq (p*u+w) - Complex.normSq (p*u-w))/(4*361) := by
  simp [dotR,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

theorem gainTurn (x y : ℂ) :
    dotR (Dynamic.gain*x) y = (2/361)*dotR x y := by
  have e : Dynamic.gain = ((2/361:ℝ):ℂ) := by
    change 2*((1/19:ℝ):ℂ)^2 = _
    push_cast
    ring
  rw [e,dotR,mul_assoc,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rfl

theorem safeTurn {u w p b : ℂ} (h : Complex.normSq (p*u-w) ≤ 361*Complex.normSq u)
    (hb : ‖b‖ ≤ 19) :
    ‖-Dynamic.gain*star b*w/361‖ ≤ ‖Dynamic.gain*(u + star p*w/361)‖ ∧
    (3/722)*Complex.normSq u ≤ dotR (Dynamic.gain*(u + star p*w/361)) u := by
  constructor
  · rw [show -Dynamic.gain*star b*w/361 = -Dynamic.gain*(star b*w/361) by ring,
      norm_mul,norm_neg,norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply componentCap
    rw [splitCross]
    have a : Complex.normSq (star b*w/361) ≤ Complex.normSq w/361 := by
      rw [map_div₀,map_mul,show Complex.normSq (star b) = Complex.normSq b by simp]
      norm_num
      linarith only [mul_le_mul_of_nonneg_right (sqCap hb) (Complex.normSq_nonneg w)]
    linarith only [h,a,Complex.normSq_nonneg (p*u),Complex.normSq_nonneg (star p*w/361)]
  · rw [gainTurn,turnCross]
    linarith only [h,Complex.normSq_nonneg (p*u+w)]

end LightDeflection.Receiver
