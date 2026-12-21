import LightDeflection.PathOrder
import LightDeflection.ShellRead
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology


variable (j : CubicSite) (t : ℤ)

def frontSlopeTerm (i : CubicSite) := inwardAxis j i * apertureMass t i * powerRate j i
def frontSlope := ∑ i ∈ cover j 2, frontSlopeTerm j t i

theorem slopeSite (ht : depth j + 4 ≤ t) (i : CubicSite) :
    HasDerivAt (fun s => inwardAxis j i * apertureMass t i * layersPower j s 2 i)
      (frontSlopeTerm j t i) 0 := by
  by_cases side : lateral i = lateral j
  · simp only [frontSlopeTerm,inwardAxis,arm,side,sub_self,neg_zero,zero_mul]
    exact hasDerivAt_const _ _
  by_cases h : depth j + 2 ≤ depth i
  · have z (s) : launchField j s 2 i = 0 := by
      rw [firstLayer j s i (by omega) (fun e => side (congrArg lateral e)),deepDark h side]
      simp
    simp only [layersPower,z,map_zero,zero_add]
    exact (powerDifferential j i h side).const_mul _
  · simp only [frontSlopeTerm,apertureOff t i (by omega),mul_zero,zero_mul]
    exact hasDerivAt_const _ _

theorem slopeFull (ht : depth j + 4 ≤ t) :
    HasDerivAt (fun s => frontMoment j s t (inwardAxis j) 2) (frontSlope j t) 0 := by
  simp_rw [shellLaw j _ 2 t (by omega)]
  exact HasDerivAt.fun_sum (fun i (_ : i ∈ cover j 2) => slopeSite j t ht i)

theorem termWeak (hj : 0 < lateral j) (ht : depth j + 4 ≤ t) (i : CubicSite)
    (hi : lateral i ≤ lateral j) :
    0 ≤ frontSlopeTerm j t i + frontSlopeTerm j t (mirror (lateral j) i) := by
  simp only [frontSlopeTerm,inwardAxis,mirrorArm,neg_neg,apertureSym]
  rcases hi.eq_or_lt with eq|lt
  · simp [arm,eq]
  by_cases h : depth j + 2 ≤ depth i
  · have p : 0 ≤ -arm (lateral j) i := neg_nonneg.mpr (sub_nonpos.mpr (by exact_mod_cast lt.le))
    have r := mul_nonneg (mul_nonneg p (apertureNonneg t i)) (sub_nonneg.mpr (powerWeak hj h lt))
    linarith only [r]
  · simp [apertureOff t i (by omega)]

theorem strictTerm (hj : 0 < lateral j) (ht : t ≤ depth j + 5) :
    0 < frontSlopeTerm j t (innerHit j) +
      frontSlopeTerm j t (mirror (lateral j) (innerHit j)) := by
  obtain ⟨u,v⟩ := innerHitPos j
  have a := aperturePos t (innerHit j) (by omega)
  have p : 0 < -arm (lateral j) (innerHit j) := by
    rw [arm,v]; push_cast; linarith
  simp only [frontSlopeTerm,inwardAxis,mirrorArm,neg_neg,apertureSym]
  linarith only [mul_pos (mul_pos p a) (sub_pos.mpr (powerStrict hj))]

theorem hitInside : innerHit j ∈ cover j 2 := by
  have h : lead j ∈ reach (tandem j) 1 := reached j 1
  have p : innerHit j ∈ reach (tandem j) 2 :=
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨_,h,Finset.mem_image.mpr ⟨flipDir 2,Finset.mem_univ _,rfl⟩⟩)
  exact Finset.mem_union_left _ (reachMono _ (by decide : 2 ≤ 2+5) p)

theorem slopePositive (hj : 0 < lateral j) (ht : depth j + 4 ≤ t) (hi : t ≤ depth j + 5) :
    0 < frontSlope j t := by
  have flippedSum : frontSlope j t = ∑ i ∈ cover j 2, frontSlopeTerm j t (mirror (lateral j) i) := by
    unfold frontSlope
    conv_lhs => arg 1; rw [← coverSym j 2]
    rw [reflected,Finset.sum_image (Function.Involutive.injective (twice (lateral j))).injOn]
  have a : 0 < frontSlope j t + frontSlope j t := by
    conv_rhs => arg 2; rw [flippedSum]
    rw [frontSlope,← Finset.sum_add_distrib]
    apply Finset.sum_pos'
    · intro i _
      rcases le_total (lateral i) (lateral j) with h|h
      · exact termWeak j t hj ht i h
      · have g : lateral (mirror (lateral j) i) = 2*lateral j - lateral i := by
          simp [mirror,lateral]; ring
        simpa only [twice,add_comm] using termWeak j t hj ht (mirror (lateral j) i) (by omega)
    · exact ⟨_,hitInside j,strictTerm j t hj hi⟩
  linarith

end LightDeflection.Dynamic.Flyby.Modes
