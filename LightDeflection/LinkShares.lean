import LightDeflection.OutwardRate

/-! Share of the first transverse difference carried by the direct χ term. -/
noncomputable section
namespace LightDeflection.Dynamic.Links
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology Stage2

def Shares (x y : ℝ) : Prop := 55*x < 100*y ∧ 100*y < 95*x

private theorem addShares {x y u v : ℝ} (h : Shares x y) (g : Shares u v) :
    Shares (x+u) (y+v) := by
  unfold Shares at *
  constructor <;> linarith

theorem scaleShares {x y t : ℝ} (h : Shares x y) (p : 0 < t) :
    Shares (t*x) (t*y) := by
  constructor
  · linarith only [mul_lt_mul_of_pos_left h.1 p]
  · linarith only [mul_lt_mul_of_pos_left h.2 p]

def unitSlope := χref*Stage2.slope/361

theorem constants : Shares receiver (2*unitSlope) ∧ Shares alternate unitSlope := by
  norm_num [Shares,unitSlope,receiver,alternate,bath,w,Stage2.slope]

variable {j : CubicSite} {d : C19Neighbor}

theorem weakShares (hj : 2 ≤ lateral j) (hd : skew d = 1) :
    Shares (viaRate j (flipDir d) - viaRate j d)
      (throughSlope j (flipDir d) - throughSlope j d) := by
  let X := c19SliceKernel (endSite j (flipDir d)) - c19SliceKernel (endSite j d)
  let Y := c19SliceKernel (nb j (flipDir d)) - c19SliceKernel (nb j d)
  have x : 0 < X := sub_pos.mpr (pairOrder (lead j) _ (leadSide j) (by omega) hd)
  have y : 0 < Y := sub_pos.mpr (pairOrder j _ rfl (by omega) hd)
  have left : viaRate j (flipDir d) - viaRate j d = X*receiver + Y*alternate := by
    rw [viaRate,viaRate,rateDifference]
    unfold X Y
    ring
  have right : throughSlope j (flipDir d) - throughSlope j d =
      X*(2*unitSlope) + Y*unitSlope := by
    unfold throughSlope carrySlope P1 X Y unitSlope
    ring
  rw [left,right]
  exact addShares (scaleShares constants.1 x) (scaleShares constants.2 y)

private theorem liftShares {f g : ℝ → ℝ} {x y : ℝ}
    (u : HasDerivAt f x 0) (v : HasDerivAt g y 0) (a : f 0 = 0) (b : g 0 = 0)
    (h : Shares x y) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, Shares (f s) (g s) := by
  have l := ((slopeRight u).const_mul 55).eventually_lt ((slopeRight v).const_mul 100) h.1
  have r := ((slopeRight v).const_mul 100).eventually_lt ((slopeRight u).const_mul 95) h.2
  filter_upwards [l,r,self_mem_nhdsWithin] with s hl hr hs
  simp only [a,b,sub_zero,smul_eq_mul] at hl hr
  have p := inv_pos.mpr (show 0 < s from hs)
  constructor <;> apply lt_of_mul_lt_mul_left _ p.le
  · linarith only [hl]
  · linarith only [hr]

theorem pairShare (hj : 2 ≤ lateral j) (hd : d ∈ outerThree) :
    ∀ᶠ s : ℝ in 𝓝[>] 0,
      Shares (via j (flipDir d) s - via j d s) (through j (flipDir d) s - through j d s) := by
  obtain ⟨r,o⟩ := outerFacts hd
  have t := (flipFacts d).1.trans r
  exact liftShares ((viaDerivative hj t).sub (viaDerivative hj r))
    ((throughDerivative hj t).sub (throughDerivative hj r))
    (by simp only [viaBase,sub_self])
    (by simp only [through,carryCore,overlapZero,sub_self])
    (weakShares hj o)


theorem sharesBounds {x y : ℝ} (h : Shares x y) :
    0 < x ∧ 0 < y ∧ 5*x < 100*(x-y) ∧ 100*(x-y) < 45*x := by
  unfold Shares at h
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem sumShares {α : Type} (D : Finset α) (p : D.Nonempty) (x y : α → ℝ)
    (h : ∀ i ∈ D, Shares (x i) (y i)) :
    Shares (∑ i ∈ D, x i) (∑ i ∈ D, y i) := by
  unfold Shares
  simp only [Finset.mul_sum]
  exact ⟨Finset.sum_lt_sum_of_nonempty p fun i hi => (h i hi).1,
    Finset.sum_lt_sum_of_nonempty p fun i hi => (h i hi).2⟩

end LightDeflection.Dynamic.Links
