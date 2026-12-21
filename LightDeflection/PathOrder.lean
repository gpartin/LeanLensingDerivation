import LightDeflection.PathDifferential
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology


theorem wPos (d : C19Neighbor) : 0 < c19Weight d := by
  unfold c19Weight; split <;> norm_num

variable (j i : CubicSite)

theorem massFlip (d : C19Neighbor) :
    pathMass j (mirror (lateral j) i) (flipDir d) = pathMass j i d := by
  rw [pathMass,← mirroredNeighbor,rayMirror,keepWeight]; rfl

theorem baseFlip : ∑ d, pathBase j (mirror (lateral j) i) d = ∑ d, pathBase j i d := by
  symm
  apply Fintype.sum_equiv flipDir
  intro d
  rw [pathBase,pathBase,massFlip,← mirroredNeighbor,sameDepth]

theorem baseFactor (d : C19Neighbor) :
    0 < (if depth j < depth (nb i d) then 1 + Stage2.bath/361 else (1:ℝ)) := by
  split
  · have h := Stage2.background_interior.1
    positivity
  · norm_num

theorem baseNonneg (d : C19Neighbor) : 0 ≤ pathBase j i d :=
  mul_nonneg (mul_nonneg (wPos _).le (rayNonneg _ _)) (baseFactor j i d).le

theorem backRay : 0 < rayWeight j (lead j) := by
  have p : nb (lead j) 14 = j := reverseSite j 17
  apply Finset.sum_pos'
  · intro d _
    split
    · exact (wPos d).le
    · exact le_rfl
  · exact ⟨14,Finset.mem_univ _,by rw [ite_eq_left p]; exact wPos _⟩

variable {j i}

theorem pathWins (hj : 0 < lateral j) (h : depth j + 2 ≤ depth i) (hi : lateral i < lateral j)
    (d : C19Neighbor) (up : depth j < depth (nb i d)) (mass : 0 < pathMass j i d) :
    pathRate j (mirror (lateral j) i) (flipDir d) < pathRate j i d := by
  have live : rayWeight j (nb i d) ≠ 0 := by
    intro z
    rw [pathMass,z,mul_zero] at mass
    exact lt_irrefl _ mass
  have ord : matterSlope (mirror (lateral j) (nb i d)) ≤ matterSlope (nb i d) := by
    rcases (compatible h hi d live).eq_or_lt with eq|lt
    · rw [fixedMirror eq]
    · exact (slopeOrder hj lt).le
  rw [pathRate,pathRate,massFlip,← mirroredNeighbor,sameDepth,ite_eq_left up,ite_eq_left up]
  exact mul_lt_mul_of_pos_left (by linarith only [ord,slopeOrder hj hi]) mass

theorem pathWeak (hj : 0 < lateral j) (h : depth j + 2 ≤ depth i) (hi : lateral i < lateral j)
    (d : C19Neighbor) :
    pathRate j (mirror (lateral j) i) (flipDir d) ≤ pathRate j i d := by
  have p : 0 ≤ pathMass j i d := mul_nonneg (wPos _).le (rayNonneg _ _)
  rcases p.eq_or_lt with eq|lt
  · simp only [pathRate,massFlip,← eq,zero_mul,le_refl]
  by_cases up : depth j < depth (nb i d)
  · exact (pathWins hj h hi d up lt).le
  · simp only [pathRate,← mirroredNeighbor,sameDepth,up,ite_false,mul_zero,le_refl]

theorem rateFlip (j i : CubicSite) :
    ∑ d, pathRate j (mirror (lateral j) i) d =
    ∑ d, pathRate j (mirror (lateral j) i) (flipDir d) :=
  (Fintype.sum_equiv flipDir _ _ (fun _ => rfl)).symm

theorem powerWeak (hj : 0 < lateral j) (h : depth j + 2 ≤ depth i) (hi : lateral i < lateral j) :
    powerRate j (mirror (lateral j) i) ≤ powerRate j i := by
  rw [powerRate,powerRate,baseFlip,rateFlip]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun d _ => pathWeak hj h hi d)
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun d _ => baseNonneg _ _ d)))
      (Complex.normSq_nonneg _)

def innerHit (j : CubicSite) := endSite j (flipDir 2)

theorem innerHitPos (j : CubicSite) :
    depth (innerHit j) = depth j + 3 ∧ lateral (innerHit j) = lateral j - 1 := by
  refine ⟨endDepth j (by decide : rise (flipDir 2) = 1),?_⟩
  rw [innerHit,endSite,lateralStep,leadSide,show skew (flipDir 2) = -1 by decide]
  ring

theorem powerStrict (hj : 0 < lateral j) :
    powerRate j (mirror (lateral j) (innerHit j)) < powerRate j (innerHit j) := by
  let d := c19Reverse (flipDir 2)
  have hit : nb (innerHit j) d = lead j := reverseSite _ _
  have mass : 0 < pathMass j (innerHit j) d := by
    rw [pathMass,hit]
    exact mul_pos (wPos _) (backRay j)
  have up : depth j < depth (nb (innerHit j) d) := by rw [hit,leadDepth]; omega
  obtain ⟨p,q⟩ := innerHitPos j
  have hi : lateral (innerHit j) < lateral j := by omega
  have h : depth j + 2 ≤ depth (innerHit j) := by omega
  have nz : launchGain j ≠ 0 := mul_ne_zero gainNe (litHead exampleLaunch (Real.pi/3) j)
  rw [powerRate,powerRate,baseFlip,rateFlip]
  apply mul_lt_mul_of_pos_left _ (Complex.normSq_pos.mpr nz)
  apply mul_lt_mul_of_pos_left
  · exact Finset.sum_lt_sum (fun e _ => pathWeak hj h hi e)
      ⟨d,Finset.mem_univ _,pathWins hj h hi d up mass⟩
  · exact mul_pos (by norm_num) (Finset.sum_pos' (fun e _ => baseNonneg _ _ e)
      ⟨d,Finset.mem_univ _,mul_pos mass (baseFactor _ _ d)⟩)

end LightDeflection.Dynamic.Flyby.Modes
