import LightDeflection.MassCompare
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

open LeanMetric

/-- Positive magnitude of the lab rest phase. -/
def phi := Real.arccos C
def reflected (y : ℝ) := -(2*phi + y)
def left (y : ℝ) := LeanMetric.shift alpha (reflected y)
def right (y : ℝ) := LeanMetric.shift beta (reflected y)

theorem ambientPhase : beta.re = C ∧ beta.im = S := by
  have e := (rotorMatch 0).self_of_nhds
  rw [turnZero,pitchZero,show load 0 0 = M by simp [load,M,rad,pop,population,radius,K]] at e
  have h : beta = (⟨C,S⟩ : ℂ) := by
    unfold beta
    rw [LightDeflection.Dynamic.Flyby.Modes.base.2.2]
    exact e
  rw [h]; exact ⟨rfl,rfl⟩

theorem trig : Real.cos phi = C ∧ Real.sin phi = S := by
  have l : 0 < C ∧ C < 1 := by norm_num [C,H,M,bath,Stage2.slope,w]
  exact ⟨Real.cos_arccos (by linarith [l.1]) l.2.le,by rw [phi,Real.sin_arccos,sinLaw]; rfl⟩

theorem restGradient (i : CubicSite) (hi : i ≠ 0) :
    HasDerivAt (fun s => Real.arccos (turn i s)) (-(H*g/S)*dclock i) 0 := by
  have h : C ≠ -1 ∧ C ≠ 1 := by norm_num [C,H,M,bath,Stage2.slope,w]
  have p := (Real.hasDerivAt_arccos (x:=turn i 0) (by rw [turnZero]; exact h.1) (by rw [turnZero]; exact h.2)).comp 0 (turnSlope i hi)
  convert p using 1 <;> try rfl
  rw [turnZero,sinLaw]
  unfold S
  ring

theorem flipped (y : ℝ) : right y = LeanMetric.shift beta y := by
  have c : C^2+S^2=1 := by linarith [sinLaw,Ssq]
  rw [right,reflected,LeanMetric.shift,LeanMetric.shift,Real.cos_neg,Real.sin_neg,
    Real.cos_add,Real.sin_add,Real.cos_two_mul,Real.sin_two_mul,trig.1,trig.2,
    ambientPhase.1,ambientPhase.2]
  linear_combination (-4*C*Real.cos y)*c

theorem isolated : 0 < left 0 := by
  obtain ⟨a,b⟩ := rotorOrder
  rw [ambientPhase.1] at a
  rw [ambientPhase.2] at b
  have cp : 0 < C := by norm_num [C,H,M,bath,Stage2.slope,w]
  have u : 0 < alpha.re*S-alpha.im*C := by
    linarith only [mul_lt_mul_of_pos_right a positiveS,mul_lt_mul_of_pos_right b cp]
  have eq : left 0 = 4*S*(alpha.re*S-alpha.im*C) := by
    rw [left,reflected,add_zero,LeanMetric.shift,Real.cos_neg,Real.sin_neg,Real.cos_two_mul,
      Real.sin_two_mul,trig.1,trig.2]
    linear_combination 4*alpha.re*sinLaw - 4*alpha.re*Ssq
  rw [eq]
  exact mul_pos (mul_pos (by norm_num) positiveS) u

def lin (y : ℝ) := left y * m22 radius0 + right y * m11 pop0
def quadratic := m11 pop0 * m22 radius0 - LeanMetric.mix radius0 pop0 ^ 2
def discr (y : ℝ) := lin y ^ 2 - 4*quadratic*left y*right y
def denom (y : ℝ) := lin y + Real.sqrt (discr y)
def spatialLoad (y : ℝ) := 2*left y*right y / denom y

theorem rightZero : right 0 = 0 := by rw [flipped]; simp [LeanMetric.shift]
theorem weight : m22 radius0 = X := rfl
theorem discPos : 0 < discr 0 := by
  have l := isolated
  have p := LightDeflection.reference.1
  simp only [discr,lin,rightZero,weight,zero_mul,mul_zero,sub_zero,add_zero]
  positivity

theorem denomStart : denom 0 = 2*left 0 * X := by
  have a := mul_pos isolated LightDeflection.reference.1
  simp only [denom,discr,lin,rightZero,weight,zero_mul,mul_zero,sub_zero,add_zero,
    Real.sqrt_sq a.le]
  ring

theorem regularData :
    DifferentiableAt ℝ left 0 ∧ DifferentiableAt ℝ discr 0 ∧
    DifferentiableAt ℝ denom 0 := by
  have a : DifferentiableAt ℝ left 0 := by unfold left reflected LeanMetric.shift; fun_prop
  have b : DifferentiableAt ℝ right 0 := by unfold right reflected LeanMetric.shift; fun_prop
  have c : DifferentiableAt ℝ discr 0 := by unfold discr lin; fun_prop
  exact ⟨a,c,(by unfold denom lin; exact (((a.mul_const _).add (b.mul_const _)).add (c.sqrt discPos.ne')) )⟩

/-- Explicit dispersion curve, parametrized by the change in lab phase. -/
theorem curve :
    ∀ᶠ y : ℝ in 𝓝 0, det alpha beta radius0 pop0 (spatialLoad y) (reflected y) = 0 := by
  obtain ⟨_,a,b⟩ := regularData
  have p : 0 < denom 0 := by rw [denomStart]; exact mul_pos (mul_pos (by norm_num) isolated) LightDeflection.reference.1
  filter_upwards [a.continuousAt.eventually (lt_mem_nhds discPos),
    b.continuousAt.eventually (lt_mem_nhds p)] with y h k
  have sq : denom y ^2 - 2*lin y*denom y + 4*quadratic*left y*right y = 0 := by
    have aux := Real.sq_sqrt h.le
    unfold denom
    have z : discr y = lin y ^2 - 4*quadratic*left y*right y := rfl
    linear_combination aux + z
  change (left y - spatialLoad y * m11 pop0)*(right y - spatialLoad y * m22 radius0) -
    (spatialLoad y * LeanMetric.mix radius0 pop0)^2 = 0
  unfold spatialLoad
  field_simp [k.ne']
  unfold lin quadratic at sq
  linear_combination left y * right y * sq

theorem inertia :
    HasDerivAt spatialLoad (2*S/X) 0 := by
  obtain ⟨a,_,b⟩ := regularData
  have p : 0 < denom 0 := by rw [denomStart]; exact mul_pos (mul_pos (by norm_num) isolated) LightDeflection.reference.1
  have r : HasDerivAt right (2*S) 0 := by
    have m := shift_slope beta id 1 (hasDerivAt_id' 0) rfl
    rw [ambientPhase.2,mul_one] at m
    simpa only [show right = LeanMetric.shift beta from funext flipped,id_eq] using m
  convert (((a.hasDerivAt.const_mul 2).mul r).div b.hasDerivAt p.ne') using 1 <;> try rfl
  simp only [Pi.mul_apply,rightZero,denomStart,zero_mul,mul_zero,zero_add,sub_zero]
  field_simp [isolated.ne',LightDeflection.reference.1.ne']

theorem consistency (i : CubicSite) (hi : i ≠ 0) :
    -(2 / deriv spatialLoad 0) * deriv (fun s => Real.arccos (turn i s)) 0 =
      potential localScale i := by
  rw [inertia.deriv,(restGradient i hi).deriv,potential,localScale,← Ssq]
  field_simp [positiveS.ne',LightDeflection.reference.1.ne']
end LightDeflection.Matter
