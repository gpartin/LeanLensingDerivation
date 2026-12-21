import LightDeflection.PairDiagonal
noncomputable section
namespace LightDeflection.Marker
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000
open LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LightDeflection.EntranceTiming
open LightDeflection.PulseSpeed LightDeflection.Receiver

/-- The two transverse components travel together. The lower estimate
does not require a relative phase between them. -/
theorem twoSided {x y p c u v w X Y : ℂ}
    (hp : ‖p‖ < 38) (hc : 12 < ‖c‖ ∧ ‖c‖ < 18)
    (hu : ‖u‖ < 38) (hv : 14 < ‖v‖ ∧ ‖v‖ < 16)
    (hw : w = p*x - c*y)
    (hx : X = Dynamic.gain * (x + star u*w/361))
    (hy : Y = -Dynamic.gain * star v*w/361) :
    (‖x‖ + ‖y‖)/2500 ≤ ‖X‖ + ‖Y‖ ∧ ‖X‖ + ‖Y‖ ≤ (‖x‖ + ‖y‖)/26 := by
  have p1 := mul_le_mul_of_nonneg_right hp.le (norm_nonneg x)
  have c1 := mul_le_mul_of_nonneg_right hc.1.le (norm_nonneg y)
  have c2 := mul_le_mul_of_nonneg_right hc.2.le (norm_nonneg y)
  have v1 := mul_le_mul_of_nonneg_right hv.1.le (norm_nonneg w)
  have v2 := mul_le_mul_of_nonneg_right hv.2.le (norm_nonneg w)
  have a := norm_sub_le (p*x) (c*y)
  rw [← hw,norm_mul,norm_mul] at a
  have b := norm_sub_le (p*x) w
  rw [show p*x-w = c*y by rw [hw]; ring,norm_mul,norm_mul] at b
  let r := star u*w/361
  have d : ‖r‖ ≤ 38*‖w‖/361 := by
    unfold r
    rw [norm_div,norm_mul,norm_star]
    norm_num
    linarith only [mul_le_mul_of_nonneg_right hu.le (norm_nonneg w)]
  have e := norm_sub_le (x+r) r
  rw [add_sub_cancel_right] at e
  rw [hx,hy,norm_mul,norm_div,norm_mul,norm_mul,norm_neg,gainNorm,norm_star]
  norm_num
  change (‖x‖+‖y‖)/2500 ≤ 2/361 * ‖x+r‖ + 2/361*‖v‖*‖w‖/361 ∧
    2/361 * ‖x+r‖ + 2/361*‖v‖*‖w‖/361 ≤ (‖x‖+‖y‖)/26
  constructor
  · linarith only [p1,c1,v1,b,d,e,norm_nonneg (x+r),norm_nonneg w]
  · linarith only [p1,c2,v2,a,d,norm_add_le x r,norm_nonneg x,norm_nonneg y,norm_nonneg w]

def distanceAt (n : ℕ) (s : ℝ) (k : ℕ) (i : CubicSite) :=
  ‖contrast n s k i‖ + ‖matterDiff n s k i‖

theorem edgeBounds (n k : ℕ) {s : ℝ} (hb : Bath (Stage2.history s))
    (i : CubicSite) (h : depth i = 2*((k:ℤ)+1)+1) :
    distanceAt n s (k+2) (back i)/2500 ≤ distanceAt n s (k+3) i ∧
      distanceAt n s (k+3) i ≤ distanceAt n s (k+2) (back i)/26 := by
  have t := diagonal n (k+1) hb i (by omega)
  have z : depth (back i) = 2*(k:ℤ)+1 := by rw [retreat]; omega
  exact twoSided (hb.bound (k+2) (back i)) (rimRadius n k false hb (back i) (by omega))
    (hb.bound (k+2) i) (hb.radius (k+2) i) (wedgeLaw n k hb (back i) z) t.1 t.2.1

theorem backOdd (k : ℕ) : back (axisCell (2*(k+1)+1)) = axisCell (2*k+1) := by
  funext l
  change axisCell (2*(k+1)+1) l + c19Coord l 14 = _
  fin_cases l <;> norm_num [axisCell,c19Coord] <;> omega

def leadingGap (n : ℕ) (s : ℝ) (k : ℕ) := distanceAt n s (k+2) (axisCell (2*k+1))

theorem gapBounds (n k : ℕ) {s : ℝ} (hb : Bath (Stage2.history s)) :
    (1/2500:ℝ)^k * leadingGap n s 0 ≤ leadingGap n s k ∧
    leadingGap n s k ≤ (1/26:ℝ)^k * leadingGap n s 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have t := edgeBounds n k hb (axisCell (2*(k+1)+1)) (by rw [axisDepth]; omega)
    rw [backOdd] at t
    rw [pow_succ,pow_succ]
    unfold leadingGap at *
    constructor <;> linarith only [t.1,t.2,ih.1,ih.2]

end LightDeflection.Marker
