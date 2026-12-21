import LightDeflection.TransportSplit
import LightDeflection.PairLedger
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology


def signedWeight (d : C19Neighbor) := sideways d * c19Weight d / 4

theorem flipSum (u : C19Neighbor → ℝ) (h : ∀ d, u (flipDir d) = u d) :
    ∑ d, signedWeight d * u d = 0 := by
  apply eq_zero_of_neg_eq
  rw [← Finset.sum_neg_distrib]
  apply Fintype.sum_equiv flipDir
  intro d
  rw [h,signedWeight,signedWeight,keepWeight,Links.sideFlip]
  ring

/-- Translate each slice back onto the active sites. The enclosing patch
must also contain their incident bonds. -/
theorem sliceShift (g : CubicSite → ℝ) (A R : Patch)
    (off : ∀ i, i ∉ A → g i = 0) (sub : expand A ⊆ R) (d : C19Neighbor) :
    (∑ i ∈ strip R 2 4, g (nb i d)) =
      ∑ k ∈ A, if 2 ≤ depth k - rise d ∧ depth k - rise d < 4 then g k else 0 := by
  let H := A.image (fun k => nb k (c19Reverse d))
  have inc : H ⊆ R := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
    exact sub (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨k,hk,Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩))
  rw [strip,Finset.sum_filter]
  have backStep' (k) : nb (nb k (c19Reverse d)) d = k := by
    have a : c19Reverse (c19Reverse d) = d := (show ∀ v, c19Reverse (c19Reverse v) = v by decide) d
    simpa only [a] using reverseSite k (c19Reverse d)
  have inj : Function.Injective (fun k => nb k (c19Reverse d)) :=
    Function.LeftInverse.injective (g:=fun i => nb i d) backStep'
  rw [← Finset.sum_subset inc (f:=fun i => if 2 ≤ depth i ∧ depth i < 4 then g (nb i d) else 0) ?_]
  · rw [Finset.sum_image inj.injOn]
    apply Finset.sum_congr rfl
    intro k _
    have rev := backStep' k
    have dep := stepDepth (nb k (c19Reverse d)) d
    rw [rev,← rise] at dep
    rw [rev,show depth (nb k (c19Reverse d)) = depth k - rise d by omega]
  · intro i _ hi
    have a : nb i d ∉ A := fun x => hi (Finset.mem_image.mpr ⟨_,x,reverseSite i d⟩)
    simp [off _ a]

theorem potentialCancel (g : CubicSite → ℝ) (A R : Patch)
    (off : ∀ i, i ∉ A → g i = 0) (sub : expand A ⊆ R) :
    (∑ i ∈ strip R 2 4, ∑ d, signedWeight d * (g (nb i d) - g i)) = 0 := by
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,Finset.sum_sub_distrib]
  apply flipSum
  intro d
  rw [sliceShift g A R off sub,sliceShift g A R off sub,(flipFacts d).1]

end LightDeflection.Dynamic.Flyby.Modes
