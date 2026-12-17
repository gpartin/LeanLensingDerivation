import LightDeflection.AllSites
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Local absolute envelope for the surviving area transfer. -/
def linkCap (x y : Q) (i j : CubicSite) :=
  (pairCost (W x j 0) (areaChange x y i 1) +
    pairCost (W x j 1) (areaChange x y i 2))/361

def varyCap (x y : Q) (i : CubicSite) :=
  ∑ d : C19Neighbor, |c19Weight d| *
    ((linkCap x y i (nb i d) + linkCap x y (nb i d) i)/2 + linkCap x y i i)

theorem linkCapBound (x y : Q) (i j : CubicSite) :
    |changeLink x y i j| ≤ linkCap x y i j := by
  rw [changeLink,linkCap,abs_div,abs_of_pos (by norm_num : (0:ℝ)<361)]
  exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans
    (add_le_add (pairCostBound _ _) (pairCostBound _ _))) (by norm_num)

theorem varyCapBound (x y : Q) (i : CubicSite) :
    |vary x y i| ≤ varyCap x y i := by
  unfold vary varyCap
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (abs_sub _ _).trans (add_le_add ?_ (linkCapBound _ _ _ _))
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans
    (add_le_add (linkCapBound _ _ _ _) (linkCapBound _ _ _ _))) (by norm_num)

def interactionCap (x y : Q) (i : CubicSite) :=
  |crossLoad x y i| + |stepLoad x y i| + varyCap x y i + varyCap y x i

theorem remainingBoundAt (x y : Q) (i : CubicSite) :
    |remaining x y i| ≤ interactionCap x y i := by
  rw [remaining,areaPart,interactionCap,add_assoc (_ + _)]
  exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _)
    ((abs_sub _ _).trans (add_le_add (varyCapBound _ _ _) (varyCapBound _ _ _))))

def bulkCap (q : History) (j : CubicSite) (n : ℕ) :=
  ∑ i ∈ screen j, |arm (lateral j) i| * interactionCap (q (n+2)) (q (n+3)) i

theorem bulkBound (q : History) (j : CubicSite) (n : ℕ) :
    |layerSum q j remaining n| ≤ bulkCap q j n := by
  unfold layerSum bulkCap
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (remainingBoundAt _ _ _) (abs_nonneg _)

theorem intervalBound (q : History) (j : CubicSite) (N m : ℕ) :
    |survivingSum q j (N+m) - survivingSum q j N| ≤
      ∑ k ∈ Finset.range m, bulkCap q j (N+k) := by
  rw [survivingSum,survivingSum,Finset.sum_range_add,add_sub_cancel_left]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => bulkBound _ _ _)

end LightDeflection.Dynamic
