import LightDeflection.LimitBound
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Effective force and centered motion of the reference field. -/
def baseCost (a b : ℂ) := pairCost a b
def referenceFeed (r : History) (n : ℕ) (i j : CubicSite) :=
  baseCost (pullC (r (n+1)) i j 0) (dc r n i 0) +
    baseCost (pullP (r (n+1)) i j 0) (dp r n i 0)

theorem scaledDot (x y : ℂ) (t : ℝ) (ht : 0 ≤ t) :
    2*t*|dotR x y| ≤ Complex.normSq x + t^2*Complex.normSq y := by
  have p := pairCostBound x ((t:ℂ)*y)
  have d : dotR x ((t:ℂ)*y) = t*dotR x y := by
    simp [dotR,Complex.mul_re,Complex.mul_im]; ring
  rw [d,abs_mul,abs_of_nonneg ht,pairCost,map_mul,Complex.normSq_ofReal] at p
  linarith only [p]

theorem scaledWork (a b c d : ℂ) (t : ℝ) (ht : 0 ≤ t) :
    t * |oneChange a b c d| ≤ bothCost a b c d + t^2 * baseCost c d := by
  have p := scaledDot (a-c) d t ht
  have k := scaledDot (b-d) c t ht
  rw [oneChange,show dotR c (b-d) = dotR (b-d) c by simp [dotR,Complex.mul_re]; ring]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) ht).trans ?_
  unfold bothCost baseCost pairCost
  linarith only [p,k]

theorem scaledFeed (q r : History) (n : ℕ) (i j : CubicSite) (t : ℝ) (ht : 0 ≤ t) :
    t * |feedPair oneChange q r n i j| ≤
    feedPair bothCost q r n i j + t^2 * referenceFeed r n i j := by
  rw [feedPair,feedPair,referenceFeed,mul_add (t^2),add_add_add_comm]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) ht).trans ?_
  rw [mul_add]
  exact add_le_add (scaledWork _ _ _ _ t ht) (scaledWork _ _ _ _ t ht)

theorem scaledLink (q r : History) (n : ℕ) (i : CubicSite) (d : C19Neighbor)
    (t : ℝ) (ht : 0 ≤ t) :
    t * |responseLink q r n i d| ≤ bondCost (feedPair bothCost q r n) i d +
      t^2 * bondCost (referenceFeed r n) i d := by
  have w : 0 ≤ c19Weight d := by unfold c19Weight; split <;> norm_num
  have p := add_le_add (scaledFeed q r n i (nb i d) t ht) (scaledFeed q r n (nb i d) i t ht)
  rw [← mul_add] at p
  have k := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (abs_sub _ _) ht).trans p) w
  rw [responseLink,abs_div,abs_mul,abs_of_nonneg w,abs_of_pos (by norm_num : (0:ℝ)<2)]
  unfold bondCost
  linarith only [k]

end LightDeflection.Dynamic
