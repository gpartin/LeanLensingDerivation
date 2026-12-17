import LeanMetric.OpticalMetric
import LeanGravityDerivation.Stage2.PointSource

/-! Exterior optical response on the actual rotating point family. -/
noncomputable section
namespace LightDeflection
open Filter Topology LeanEinstein LeanEinstein.Stage2 LeanMetric
open LeanMetric.Interval LeanMetric.Regulation LeanMetric.Ranging
open scoped LeanEinstein.Stage2

def X : ℝ := χref ^ 2 / 361
def Z : ℝ := bath / 361
def A : ℝ := K / 361
def speedSq (x : ℝ) := fast x (exterior A x)
def F := speedSq X
def eta := X * deriv speedSq X / F

theorem reference :
    0 < X ∧ X < 1 ∧ 0 < Z ∧ exterior A X = Z ∧ prepared X Z := by
  norm_num [X, Z, A, prepared, exterior, K, bath, Stage2.slope, w]

theorem smooth : DifferentiableAt ℝ speedSq X := by
  have hp : 0 < exterior A X := reference.2.2.2.1.symm ▸ reference.2.2.1
  have hd := (discriminant (x:=X) hp).ne'
  have h : DifferentiableAt ℝ (fun y => disc y (exterior A y)) X := by
    unfold disc exterior
    fun_prop
  have h' : DifferentiableAt ℝ (fun y => 1+y+exterior A y) X := by
    unfold exterior
    fun_prop
  exact (h'.add (h.sqrt hd)).div_const 2

theorem data : 1 < F ∧ shell X Z F = 0 ∧
    (2*F-1-X-Z)*deriv speedSq X = F-1-15*(X-1)^4*F := by
  have eq : ∀ᶠ y in 𝓝 X, shell y (exterior A y) (speedSq y) = 0 := by
    have hc : ContinuousAt (exterior A) X := by unfold exterior; fun_prop
    have hp : 0 < exterior A X := by rw [reference.2.2.2.1]; exact reference.2.2.1
    filter_upwards [hc.eventually (lt_mem_nhds hp)] with y hy
    exact (fast_law (x:=y) hy).2
  have h := Ranging.derivative smooth.hasDerivAt eq
  rw [reference.2.2.2.1] at h
  refine ⟨?_,?_,h⟩ <;> rw [F,speedSq,reference.2.2.2.1]
  · exact (fast_law reference.2.2.1).1
  · exact (fast_law reference.2.2.1).2

/-- Sign is determined by the population response as well as the clock. -/
theorem outward : eta < 0 := by
  obtain ⟨hx, hx', _, _, prep⟩ := reference
  obtain ⟨hf,root,dg⟩ := data
  have h := (exterior_sign hx' hx hf root prep dg).1.mpr (by norm_num [test,X])
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hx h) (by linarith)

/-- Relative squared wave number at fixed frequency in ambient coordinates. -/
def indexSq (d : ℝ) := F / speedSq (X*(1-d)^2)

theorem base : indexSq 0 = 1 := by
  have hf : F ≠ 0 := by linarith [data.1]
  simpa [indexSq,F] using div_self hf

set_option maxHeartbeats 1200000 in
private theorem indexSlope {f : ℝ → ℝ} {x : ℝ} (df : DifferentiableAt ℝ f x)
    (hf : f x ≠ 0) : HasDerivAt (fun d : ℝ => f x / f (x*(1-d)^2))
      (2*(x*deriv f x/f x)) 0 := by
  have h : HasDerivAt (fun d : ℝ => x*(1-d)^2) (x*(-2)) 0 := by
    have h0 := ((((hasDerivAt_id' (0:ℝ)).const_sub 1).pow 2).const_mul x)
    norm_num at h0
    simpa using! h0
  have g : HasDerivAt f (deriv f x) (x*(1-(0:ℝ))^2) := by simpa using df.hasDerivAt
  have hh : HasDerivAt (fun d : ℝ => f (x*(1-d)^2)) (deriv f x * (x*(-2))) 0 :=
    g.comp 0 h
  have res := (hasDerivAt_const (0:ℝ) (f x)).div hh (by simpa using hf)
  simp only [sub_zero,one_pow,mul_one,zero_mul,zero_sub] at res
  have e : -(f x * (deriv f x * (x * -2))) / f x ^ 2 = 2*(x*deriv f x/f x) := by
    field_simp
  rw [e] at res
  exact res

theorem response : HasDerivAt indexSq (2*eta) 0 :=
  indexSlope smooth (show F ≠ 0 by linarith [data.1])

end LightDeflection
