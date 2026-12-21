import LightDeflection.BodyCone
import LightDeflection.BodyBeat
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

/-- Flux per unit weight and squared probe amplitude, divided by S. -/
def probeLink (e v : ResponseField) (n : ℕ) (i j : CubicSite) (s : ℝ) :=
  -(1/361:ℝ) * (star (sheet n s i + correction e v n i s) *
    (sheet n s j + correction e v n j s)).im / S

theorem cleanLink (n : ℕ) (i j : CubicSite) (s : ℝ) :
    -(1/361:ℝ) * (star (sheet n s i) * sheet n s j).im / S = rotorFlow i j n s := by
  have a : star LeanMetric.alpha * LeanMetric.alpha = 1 := by
    change starRingEnd ℂ _ * _ = _
    rw [← Complex.normSq_eq_conj_mul_self,LeanMetric.norm_unit LeanMetric.reference_rotors.1]
    simp
  have z : star (sheet n s i) * sheet n s j =
      ↑(rad s i * rad s j) * (beat i j s)^n := by
    unfold sheet beat
    simp only [star_mul,star_neg,star_pow,show star (rad s i:ℂ) = ↑(rad s i) by simp,Complex.ofReal_mul]
    calc
      _ = (star LeanMetric.alpha * LeanMetric.alpha)^n *
          ((rad s i:ℂ)*↑(rad s j)*(star (tuned i s)*tuned j s)^n) := by
            simp only [mul_pow]
            ring
      _ = _ := by rw [a,one_pow,one_mul]
  rw [z,rotorFlow]
  simp [Complex.mul_im]
  ring

theorem silent.conjugate {f : ℝ → ℂ} (a : silent f) : silent (fun s => star (f s)) :=
  ⟨by simp [a.1],by simpa using a.2.star⟩

theorem linkRate {e v : ResponseField} {A : Patch} (t : Tangent e v A) {n : ℕ}
    {i j : CubicSite} (hi : safe A n i) (hj : safe A n j) :
    HasDerivAt (probeLink e v n i j) (n * (localScale*(dclock j-dclock i))) 0 := by
  have a := quietCorrection (quietCone t n i hi).1
  have b := quietCorrection (quietCone t n j hj).1
  have u := (sheetSlope n (safeOff hi)).differentiableAt
  have w := (sheetSlope n (safeOff hj)).differentiableAt
  have z := (a.conjugate.byField w).add
    (b.byField (g:=fun s => star (sheet n s i + correction e v n i s))
      (u.add a.2.differentiableAt).star)
  have dz := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 z.2
  have hz := ((dz.const_mul (-(1/361:ℝ))).div_const S).add (rotorRate i j (safeOff hi) (safeOff hj) n)
  convert hz using 1
  · funext s
    rw [Pi.add_apply,← cleanLink,probeLink]
    simp only [Function.comp_apply,Complex.imCLM_apply,star_add]
    simp only [Complex.mul_im,Complex.add_im,Complex.add_re]
    ring
  · simp

end LightDeflection.Matter
