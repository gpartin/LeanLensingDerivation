import LightDeflection.OwnDirection
import LightDeflection.ParityEnergy
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (j : CubicSite) (s : ℝ) (n : ℕ) (l : ℤ)

def belt := strip (cover j n) l (tipCut j n)
def commonWave := evenPart (lateral j) (launchField j s)
def forceWave := twiceSummed (oddPart (lateral j) (increment j s))

theorem beltFlip (f : CubicSite → ℝ) :
    (∑ i ∈ belt j n l, f (mirror (lateral j) i)) = ∑ i ∈ belt j n l, f i := by
  have sym : reflected (lateral j) (belt j n l) = belt j n l := by
    ext i
    have a := flipMember (lateral j) (belt j n l) (mirror (lateral j) i)
    rw [twice] at a
    have b := flipMember (lateral j) (cover j n) i
    rw [coverSym] at b
    rw [a]
    simp only [belt,strip,Finset.mem_filter,b,sameDepth]
  conv_rhs => arg 1; rw [← sym]
  rw [reflected,Finset.sum_image (Function.Involutive.injective (twice (lateral j))).injOn]

theorem beltWide (r : Coordinate) :
    trailMoment j s n l r = ∑ i ∈ belt j n l, r i * waveCost (launchField j s) n i := by
  have sub : cloud j n ⊆ cover j n :=
    Finset.Subset.trans (reachMono _ (by omega : n+1 ≤ n+5)) Finset.subset_union_left
  unfold trailMoment
  change (∑ i ∈ strip (cloud j n) l (tipCut j n), r i * waveCost (launchField j s) n i) = _
  apply Finset.sum_subset (Finset.filter_subset_filter _ sub)
  intro i hi off
  have h : i ∉ cloud j n := fun u => off (Finset.mem_filter.mpr ⟨u,(Finset.mem_filter.mp hi).2⟩)
  exact mul_eq_zero_of_right _ (Carrier.offEnergy (setup j) s (N:=n) h)

theorem sideForces :
    trailMoment j s n l (inwardAxis j) =
      ∑ i ∈ belt j n l, inwardAxis j i * (2*overlapCost (commonWave j s) (forceWave j s) n i) := by
  rw [beltWide]
  have aux := beltFlip j n l (fun i => inwardAxis j i * waveCost (launchField j s) n i)
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [two_mul,← aux,aux]
  conv_lhs => arg 2; rw [← aux]
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [inwardAxis,mirrorArm,commonWave,forceWave,← oddHistory]
  linear_combination -arm (lateral j) i * (parityPair (launchField j s) (lateral j) n i).1

def beltCost (f : Field) := ∑ i ∈ belt j n l, waveCost f n i

theorem costForces :
    stripEnergy j s n l (tipCut j n) =
      beltCost j n l (commonWave j s) + beltCost j n l (forceWave j s) := by
  have w := beltWide j s n l (fun _ => 1)
  simp only [trailMoment,one_mul] at w
  unfold stripEnergy
  rw [w]
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [two_mul]
  conv_lhs => arg 2; rw [← beltFlip j n l (waveCost (launchField j s) n)]
  simp only [beltCost,← Finset.sum_add_distrib,Finset.mul_sum,commonWave,forceWave,← oddHistory]
  exact Finset.sum_congr rfl fun i _ => (parityPair (launchField j s) (lateral j) n i).2

end LightDeflection.Dynamic.Flyby.Modes
