import LightDeflection.PushMotion
import LightDeflection.BodyExtension
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

/-- The two-site experiment with independent real inputs at both ends. -/
def pairSpeed (i j : CubicSite) (u : Shape) (a : ℝ) (x : Shape) :=
  let y := center u {i,j} (launchPair {i,j} x a 0) (history 0)
  (y 2 - y 1) / (1/19)

variable {i j : CubicSite} {u : Shape}

theorem onlyDifference (e : Link i j) (hi : i ≠ 0) (hj : j ≠ 0)
    (hu : u j-u i = 1) (a : ℝ) (x : Shape) :
    pairSpeed i j u a x = mobility a * (x j-x i) := by
  have h := environment.self_of_nhds.1
  have l := (onPair {i,j} x a i (by simp) hi).self_of_nhds
  have r := (onPair {i,j} x a j (by simp) hj).self_of_nhds
  have t : flow (launchPair {i,j} x a 0 2) i j = linkFlow i j a (x j-x i) 0 := by
    rw [flowArea,l,r]
    simp [linkFlow,beat,tuned,turnZero,pitchZero,Fin.sum_univ_succ,Complex.mul_im,Complex.mul_re]
    ring
  have z := (shortCenter (pairDressed {i,j} x a h) e rfl (noOuter _ _ _ h) u).2
  rw [t,hu,(chargePair e x a).self_of_nhds] at z
  unfold pairSpeed
  dsimp only
  rw [z,← linkBase i j,linkAccel]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

/-- Signed change in field momentum per unit axial push at zero source. -/
def impulseUnit : ℝ := 2*S*Real.sqrt bath/(1/19)
def impulseAt (i j : CubicSite) (a : ℝ) (x : Shape) (k : CubicSite) :=
  ((priorPair {i,j} (fun _ => 0) a 0).psi k 2 -
    (priorPair {i,j} x a 0).psi k 2) / (1/19:ℂ)

theorem impulseSize (i j : CubicSite) (a : ℝ) (x : Shape) {k : CubicSite}
    (hk : k ∈ ({i,j} : Patch)) :
    ‖impulseAt i j a x k‖ = impulseUnit * |x k| := by
  have b := environment.self_of_nhds
  have v : ‖(history 0 1).psi k 2‖ = Real.sqrt bath := by
    rw [← popZero k,← (b.2 1 k).2,Real.sqrt_sq (norm_nonneg _)]
  have e : impulseAt i j a x k =
      (↑(2*S*x k):ℂ) * (history 0 1).psi k 2 / (1/19:ℂ) := by
    simp only [impulseAt,priorPair,hk,ite_true]
    simp [offsetP,pitchZero]
  rw [e,norm_div,norm_mul,v,Complex.norm_real,Real.norm_eq_abs]
  simp [abs_mul,abs_of_pos positiveS,impulseUnit]
  ring

def pushCost (i j : CubicSite) (a : ℝ) (x : Shape) :=
  (‖impulseAt i j a x i‖^2 + ‖impulseAt i j a x j‖^2)/2

/-- Cost is half the squared change of field momentum. It is not a
conserved lattice energy or the total energy change of the launch. -/
def resistance (a : ℝ) := impulseUnit / mobility a

theorem minimumPush (e : Link i j) (hi : i ≠ 0) (hj : j ≠ 0)
    (hu : u j-u i = 1) {a : ℝ} (ha : a ≠ 0) (x : Shape) :
    pushCost i j a x =
      (resistance a * pairSpeed i j u a x)^2 / 4 +
      (impulseUnit*(x i+x j))^2 / 4 := by
  rw [onlyDifference e hi hj hu,pushCost,impulseSize _ _ _ _ (by simp),
    impulseSize _ _ _ _ (by simp),resistance,← mul_assoc,div_mul_cancel₀ _ (mobile ha).ne',
    mul_pow,mul_pow,sq_abs,sq_abs]
  ring

theorem resistanceLaw {a : ℝ} (ha : a ≠ 0) :
    resistance a * fallScale a = 2*Real.sqrt bath*g := by
  have := positiveS
  unfold resistance impulseUnit mobility fallScale H
  field_simp

theorem optimalKick (e : Link i j) (hi : i ≠ 0) (hj : j ≠ 0)
    (hu : u j-u i = 1) {a : ℝ} (ha : a ≠ 0) (v : ℝ) :
    ∃ x, pairSpeed i j u a x = v ∧
      pushCost i j a x = (resistance a * v)^2 / 4 ∧
      ∀ y, pairSpeed i j u a y = v → pushCost i j a x ≤ pushCost i j a y := by
  let x : Shape := fun l => if l = j then v/(2*mobility a) else -v/(2*mobility a)
  have z : x i + x j = 0 := by simp [x,e.ne,neg_div]
  have m : pairSpeed i j u a x = v := by
    rw [onlyDifference e hi hj hu]
    simp [x,e.ne]
    have := mobile ha
    field_simp
    ring
  have c : pushCost i j a x = (resistance a * v)^2 / 4 := by
    rw [minimumPush e hi hj hu ha,m,z]
    ring
  refine ⟨x,m,c,?_⟩
  intro y hy
  rw [c,minimumPush e hi hj hu ha,hy]
  exact le_add_of_nonneg_right (by positivity)

end LightDeflection.Matter
