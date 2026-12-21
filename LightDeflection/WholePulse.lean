import LightDeflection.EnvelopeMass
import LightDeflection.LowerArrival
noncomputable section
namespace LightDeflection.PulseComparison
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic hiding ratio
open LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes hiding A B
open LightDeflection.PulseSpeed
open LightDeflection.MaxwellReuse

open MeasureTheory Set
set_option maxHeartbeats 600000

theorem wholeWeights {p q u v d : ℝ} (a : 0 ≤ p) (b : 0 ≤ d)
    (pos : 0 < u) (gap : 2*v*u < q) (c : 0 ≤ v) :
    v * (u*captured p) < q*captured d := by
  have t := (areaRange a).2
  have r := (areaRange b).1
  have z := areaPos
  calc
    _ ≤ v * (u*area) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left t pos.le) c
    _ < q*(area/2) := by linarith only [mul_lt_mul_of_pos_right gap z]
    _ ≤ _ := mul_le_mul_of_nonneg_left r (by nlinarith)


/-- Integrate the limiting χ envelopes AFTER taking their respective limits.
This is not an interchange of an infinite-time sum with the weak-probe limit. -/
def intensity (f : ℝ → ℝ) (u : ℂ) := ∫ t in Ici (0:ℝ), (‖u‖*f t)^2

theorem pulseArea (u : ℂ) (d : ℝ) :
    intensity (fun t => |Real.sinc ((d-t)/2)|) u = ‖u‖^2*captured d := by
  simp only [intensity,mul_pow,sq_abs,captured,profileSq,integral_const_mul]

theorem stronger {x y : ℝ} (l : Low x) (h : High y) (j : CubicSite) (s : ℝ)
    {n : ℕ} (hn : n=0 ∨ n=1) {z : ℝ} (hz : 0 ≤ z) :
    let u := amplitude y (trace j s) n
    let v := amplitude x (trace j s) n
    0 < intensity (PulseSpeed.signal y z) u ∧
    50*intensity (PulseSpeed.signal y z) u < intensity (lowSignal x z) v := by
  intro u v
  have a := mul_nonneg (positiveDelay h).le hz
  have b := mul_nonneg (lowSpeed l).1.le hz
  have g : 10*‖u‖ < ‖v‖ := launchOrder h l j s n hn
  have p : 0 < ‖u‖ := by
    unfold u
    rw [initialSize y j s n hn,← initialSize y j s 0 (Or.inl rfl),
      ← controlValue h.2.2.2.2 j s 0]
    exact (controlOrder h l 0).1
  unfold PulseSpeed.signal lowSignal
  rw [pulseArea,pulseArea]
  refine ⟨mul_pos (sq_pos_of_pos p)
    (lt_of_lt_of_le (half_pos areaPos) (areaRange a).1),wholeWeights a b (sq_pos_of_pos p) ?_ (by norm_num)⟩
  nlinarith only [pow_lt_pow_left₀ g (by positivity) (by decide : (2:ℕ) ≠ 0)]

attribute [local irreducible] amplitude harmonic MaxwellReuse.control velocity
theorem linkGap {x y : ℝ} (l : Low x) (h : High y) {d : ℤ} (lo : 1 ≤ d) (hi : d ≤ 2) :
    0 < link (-y) d (amplitude y control 0) ∧
    36*link (-y) d (amplitude y control 0) < link (-x) d (amplitude x control 0) := by
  obtain ⟨p,q,_⟩ := forwardControl h l lo hi 0
  simpa only [link,pivot,pow_zero,one_mul] using And.intro p q

theorem weightedArea (d p : ℝ) :
    (∫ t in Ici (0:ℝ), p*|Real.sinc ((d-t)/2)|^2) = p*captured d := by
  simp only [integral_const_mul,sq_abs,captured,profileSq]

attribute [local irreducible] link captured
/-- Integral of the separate monochromatic current weighted by the squared
limiting envelope, evaluated with each mode's own delay. -/
theorem currentComparison {x y : ℝ} (l : Low x) (h : High y)
    {d : ℤ} (lo : 1 ≤ d) (hi : d ≤ 2) {z : ℝ} (hz : 0 ≤ z) :
    let u := amplitude y control 0
    let v := amplitude x control 0
    18*(∫ t in Ici (0:ℝ), link (-y) d u * (PulseSpeed.signal y z t)^2) <
      ∫ t in Ici (0:ℝ), link (-x) d v * (lowSignal x z t)^2 := by
  intro u v
  obtain ⟨p,q⟩ := linkGap l h lo hi
  unfold PulseSpeed.signal lowSignal
  rw [weightedArea,weightedArea]
  refine wholeWeights (mul_nonneg (positiveDelay h).le hz) (mul_nonneg (lowSpeed l).1.le hz)
    p ?_ (by norm_num)
  linarith only [q]

end LightDeflection.PulseComparison
