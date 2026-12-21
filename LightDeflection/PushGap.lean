import LightDeflection.PushGravity
import LightDeflection.PushTrace
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

theorem spinGap (n : ℕ) :
    (LeanMetric.alpha^n).im ≠ 0 ∨ (LeanMetric.alpha^(n+1)).im ≠ 0 := by
  have u := LeanMetric.norm_unit LeanMetric.reference_rotors.1
  have w : 0 < LeanMetric.alpha.im := LeanMetric.reference_rotors.2.2.2.1
  have e : Complex.normSq (LeanMetric.alpha^n) = 1 := by simp [map_pow,u]
  by_contra! h
  have z := h.2
  rw [pow_succ,Complex.mul_im,h.1,zero_mul,add_zero] at z
  have r := (mul_eq_zero.mp z).resolve_right w.ne'
  rw [Complex.normSq_apply,r,h.1] at e
  norm_num at e

variable {i j : CubicSite} (x : Shape) (a : ℝ) {s : ℝ}

def gapAt (i j : CubicSite) (x : Shape) (a s : ℝ) (n : ℕ) :=
  cloudExcess (launchPair {i,j} x a s) (history s) (n+2) (nose i (n+1)) -
    excess (launchPair {i,j} x a s) (history s) (n+2) (nose i (n+1))

theorem mismatchLaw (e : Link i j) (h : Bath (history s)) (n : ℕ) :
    gapAt i j x a s n =
      -(2/361:ℝ)^(n+1)*rad s (nose i (n+1))*supplement i s*
        (LeanMetric.alpha^n).im / (1/19) := by
  obtain ⟨p,r⟩ := farTrace e x a h n
  rw [gapAt,p,sub_zero,r]

theorem recurrentMismatch (e : Link i j) (hi : i ≠ 0) :
    ∀ᶠ s : ℝ in 𝓝 0, gapAt i j x a s 1 < 0 ∧
      ∀ n, gapAt i j x a s n ≠ 0 ∨ gapAt i j x a s (n+1) ≠ 0 := by
  filter_upwards [environment,positiveDose hi] with s h p
  have r (l) : 0 < rad s l := by rw [← (h.2 1 l).1]; linarith [(h.1.radius 1 l).1]
  have t : 0 < LeanMetric.alpha.im := LeanMetric.reference_rotors.2.2.2.1
  have d : 0 < supplement i s := div_pos p (mul_pos (r i) t)
  have m (n) (z : (LeanMetric.alpha^n).im ≠ 0) : gapAt i j x a s n ≠ 0 := by
    rw [mismatchLaw x a e h.1]
    have := r (nose i (n+1))
    rw [neg_mul,neg_mul]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by positivity)) z) (by norm_num)
  constructor
  · rw [mismatchLaw x a e h.1,pow_one,neg_mul,neg_mul,neg_mul,neg_div]
    have := r (nose i (1+1))
    exact neg_lt_zero.mpr (by positivity)
  · intro n
    exact (spinGap n).imp (m n) (m (n+1))

theorem mismatchTail (e : Link i j) (h : Bath (history s)) :
    Summable (fun n => gapAt i j x a s n) := by
  let k := 19*16*|supplement i s| * (2/361)
  have z := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2/361) (by norm_num)
  apply Summable.of_norm_bounded (z.mul_left k)
  intro n
  have u := LeanMetric.norm_unit LeanMetric.reference_rotors.1
  have b : ‖LeanMetric.alpha‖ = 1 := by
    rw [Complex.normSq_eq_norm_sq] at u
    nlinarith [norm_nonneg LeanMetric.alpha]
  have c : |(LeanMetric.alpha^n).im| ≤ 1 := by
    simpa [norm_pow,b] using Complex.abs_im_le_norm (LeanMetric.alpha^n)
  have r : |rad s (nose i (n+1))| ≤ 16 := by
    have l := h.radius 1 (nose i (n+1))
    rw [clockMatch,axialC,pow_one,norm_mul,b,one_mul,Complex.norm_real,Real.norm_eq_abs] at l
    exact l.2.le
  rw [mismatchLaw x a e h,Real.norm_eq_abs,abs_div,abs_mul,abs_mul,abs_mul,abs_neg,
    abs_of_pos (by positivity : 0 < (2/361:ℝ)^(n+1)),abs_of_pos (by norm_num : (0:ℝ) < 1/19)]
  calc
    _ ≤ (2/361:ℝ)^(n+1)*16*|supplement i s| * 1/(1/19) := by gcongr
    _ = _ := by unfold k; rw [pow_succ]; ring

end LightDeflection.Matter
