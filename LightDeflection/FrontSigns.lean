import LightDeflection.SignedFront
import LightDeflection.ClockSigns

noncomputable section
namespace LightDeflection.Dynamic.Flyby
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

open Stage2

variable (a : Launch) (e : ℝ) (j : CubicSite)

def leading (s : ℝ) (n : ℕ) :=
  scan (pair a e j) (station j (n+1)) mass s (n+1)

def envelope (s : ℝ) (n : ℕ) :=
  (19-a.bias)/2 * (2/361:ℝ)^(n+1) * rad s (nose j (n+2))

theorem frontLaw {s : ℝ} (hb : Bath (history s)) (n : ℕ) :
    leading a e j s n = envelope a j s n * (rotor^(n+1)).re := by
  have q (i) : (history s (n+1)).chi i 2 =
      rotor^(n+1) * (rad s i : ℂ) := by
    simp [history,bodyHistory,V37WeakSourceBalance.rotatingLayers,c3ScaleComplex,
      c3ScaleReal,haloDirection,basis,rotor,V2.clockAmplitude,rad]
  have g : gain = ((2/361:ℝ):ℂ) := by norm_num [gain,Wave.tick,ApprovedLight.step]
  rw [leading,signedFront a e j hb,q,g,← Complex.ofReal_pow]
  have prod (x y : ℝ) (z : ℂ) : dotR (z * (x:ℂ)) ((y:ℂ) * ((a.bias:ℂ)-19)) =
      z.re * x * y * (a.bias - 19) := by
    simp [dotR,Complex.mul_re,Complex.mul_im]
    ring
  rw [prod,envelope]
  ring

theorem biasGap : 0 < 19-a.bias := by
  nlinarith [a.radius,sq_pos_of_ne_zero a.lit]

theorem frontBounds :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ n, 0 < envelope a j s n ∧
      |leading a e j s n| ≤ 8*(19-a.bias) * (2/361:ℝ)^(n+1) := by
  filter_upwards [environment] with s h
  intro n
  have x := h.1.radius (n+1) (nose j (n+2))
  rw [(h.2 _ _).1] at x
  have gap := biasGap a
  have p : 0 < rad s (nose j (n+2)) := by linarith [x.1]
  have w : 0 < envelope a j s n := by unfold envelope; positivity
  refine ⟨w,?_⟩
  have u : ‖rotor‖ = 1 := by
    have k := rotorUnit
    rw [Complex.normSq_eq_norm_sq] at k
    nlinarith [norm_nonneg rotor]
  have v : |(rotor^(n+1)).re| ≤ 1 := by
    simpa only [norm_pow,u,one_pow] using Complex.abs_re_le_norm (rotor^(n+1))
  rw [frontLaw a e j h.1,abs_mul,abs_of_pos w]
  apply (mul_le_of_le_one_right w.le v).trans
  unfold envelope
  linarith only [mul_le_mul_of_nonneg_left x.2.le
    (show 0 ≤ (19-a.bias)/2*(2/361:ℝ)^(n+1) by positivity)]

theorem changingSign :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ n,
      (leading a e j s n < 0 ∨ leading a e j s (n+4) < 0 ∨ leading a e j s (n+8) < 0) ∧
      (0 < leading a e j s n ∨ 0 < leading a e j s (n+4) ∨ 0 < leading a e j s (n+8)) := by
  filter_upwards [environment,frontBounds a e j] with s h hs
  intro n
  have neg (m) : leading a e j s m < 0 ↔ (rotor^(m+1)).re < 0 := by
    rw [frontLaw a e j h.1]
    constructor
    · intro h
      exact lt_of_not_ge (fun p => (not_le.mpr h) (mul_nonneg (hs m).1.le p))
    · exact mul_neg_of_pos_of_neg (hs m).1
  have pos (m) : 0 < leading a e j s m ↔ 0 < (rotor^(m+1)).re := by
    rw [frontLaw a e j h.1]
    exact mul_pos_iff_of_pos_left (hs m).1
  simp only [neg,pos,show n+4+1 = n+1+4 by omega,show n+8+1 = n+1+8 by omega]
  exact clockSigns (n+1)

theorem frontSummable : ∀ᶠ s : ℝ in 𝓝 0, Summable (leading a e j s) := by
  filter_upwards [frontBounds a e j] with s h
  have q := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2/361) (by norm_num)
  exact ((q.mul_left (8*(19-a.bias))).comp_injective (show Function.Injective
    (fun n : ℕ => n+1) from Nat.succ_injective)).of_norm_bounded
    (fun n => by rw [Real.norm_eq_abs]; exact (h n).2)

end LightDeflection.Dynamic.Flyby
