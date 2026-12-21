import LightDeflection.MassCurrent
import LightDeflection.MassSurface
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

/- Keep the imaginary part, and hence the initial charge, exactly fixed.
These are free two-layer data, not necessarily local eigenmodes. -/
def prepare (k : ℝ) : Prior := fun i s => ⟨C+k*(turn i s-C),S⟩

theorem sameControl (k : ℝ) (i : CubicSite) :
    prepare k i 0 = uniform i 0 ∧ tuned i 0 = uniform i 0 := by
  simp [prepare,uniform,tuned,turnZero,pitchZero]

theorem sameDose (k : ℝ) (v : Shape) (s t : ℝ) (i : CubicSite) :
    charge (before v (prepare k) t s) (now v t s) i =
      charge (before v uniform t s) (now v t s) i := by
  simp [charge,LeanGauge.Matter.charge,LeanGauge.Matter.cross,asState,before,now,
    Fin.sum_univ_succ,Complex.mul_im,prepare,uniform]

theorem adjustRaw (k : ℝ) (i j : CubicSite) (s t : ℝ) :
    raw (prepare k) i j s t = (1-k/2) * raw uniform i j s t := by
  simp [raw,phaseOut,prepare,uniform,Complex.mul_im,pow_two]
  ring

theorem identicalChargeTest (k : ℝ) (t s : ℝ) {v : Shape} {i j : CubicSite}
    (hi : i ≠ 0) (hj : j ≠ 0) (a : flatAt v i) (b : flatAt v j)
    (p : 0 ≤ pop s i) (q : 0 ≤ pop s j) :
    flow (probe v (prepare k) t s 2) i j =
    (1-k/2) * flow (probe v uniform t s 2) i j := by
  rw [rawCurrent _ t s hi hj a b p q,rawCurrent _ t s hi hj a b p q,adjustRaw]
  ring

theorem adjustedMeasure (k : ℝ) : measures (prepare k) ((1-k/2)*fixedScale) := by
  intro i j hi hj
  have eq : reading (prepare k) i j = fun s => (1-k/2)*reading uniform i j s := by
    funext s
    rw [← rawZero,← rawZero,adjustRaw]
    ring
  rw [eq,mul_assoc]
  exact ((twoReadings i j hi hj).2).const_mul _

theorem surfaceFailure {A : Patch} (ha : surrounds A) :
    deriv (fun s => across A (fun i j => reading (prepare 2) i j s)) 0 = 0 ∧
    deriv (fun s => across A (fun i j => reading (prepare 4) i j s)) 0 < 0 := by
  rw [(surfaceLaw ha (adjustedMeasure 2)).deriv,(surfaceLaw ha (adjustedMeasure 4)).deriv]
  have h := distinctScale.1.trans distinctScale.2
  norm_num
  linarith

/-- No choice of finite measurement patch requires a global transverse excitation. -/
def coat (A : Patch) : Shape :=
  fun i => if i ∈ expand (expand A) then 1 else 0

theorem covers (A : Patch) (i : CubicSite) (hi : i ∈ A) (d : C19Neighbor) :
    flatAt (coat A) i ∧ flatAt (coat A) (nb i d) := by
  have a : i ∈ expand A := Finset.mem_union_left _ hi
  have b : nb i d ∈ expand A := by by_contra h; exact (around h (c19Reverse d)) (by rw [reverseSite]; exact hi)
  have f (x) (hx : x ∈ expand A) : flatAt (coat A) x := by
    unfold flatAt coat
    exact ⟨ite_eq_left (Finset.mem_union_left _ hx),fun t =>
      ite_eq_left (by by_contra h; exact around h (c19Reverse t) (by rw [reverseSite]; exact hx))⟩
  exact ⟨f i a,f _ b⟩
end LightDeflection.Matter
