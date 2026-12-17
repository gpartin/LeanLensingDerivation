import LightDeflection.Flow
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Local square costs. Neither signs nor source derivatives enter. -/
def pairCost (a b : ℂ) := (Complex.normSq a + Complex.normSq b)/2
theorem pairCostBound (a b : ℂ) : |dotR a b| ≤ pairCost a b := by
  simp only [abs_le,pairCost,dotR,Complex.mul_re,Complex.star_def,Complex.conj_re,
    Complex.conj_im,Complex.normSq_apply]
  constructor
  · nlinarith [sq_nonneg (a.re+b.re),sq_nonneg (a.im+b.im)]
  · nlinarith [sq_nonneg (a.re-b.re),sq_nonneg (a.im-b.im)]

def fieldCost (q : History) (n : ℕ) (i j : CubicSite) :=
  pairCost ((q n).chi j 0) ((q (n+1)).chi i 0)
def forceCost (q : History) (n : ℕ) (i j : CubicSite) :=
  pairCost (-adj ((q (n+1)).psi i) (W (q (n+1)) j) 0 / 361) (dc q n i 0) +
  pairCost (pullP (q (n+1)) i j 0) (dp q n i 0)

def bondCost (f : CubicSite → CubicSite → ℝ) (i : CubicSite) (d : C19Neighbor) :=
  c19Weight d * (f i (nb i d) + f (nb i d) i) / 2

private theorem twoCosts {x y p r : ℝ} (d : C19Neighbor) (a : |x| ≤ p) (b : |y| ≤ r) :
    |c19Weight d * (x-y)/2| ≤ c19Weight d*(p+r)/2 := by
  have w : 0 ≤ c19Weight d := by unfold c19Weight; split <;> norm_num
  rw [abs_div,abs_mul,abs_of_nonneg w,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((abs_sub x y).trans (add_le_add a b)) w) (by norm_num)

theorem directBound (q : History) (n : ℕ) (i : CubicSite) (d : C19Neighbor) :
    |halfLink q n i d| ≤ bondCost (fieldCost q n) i d :=
  twoCosts d (pairCostBound _ _) (pairCostBound _ _)

theorem mixedBound (q : History) (n : ℕ) (i : CubicSite) (d : C19Neighbor) :
    |mixedLink q n i d| ≤ bondCost (forceCost q n) i d := by
  have h (x y) : |mixedFeed q n x y| ≤ forceCost q n x y :=
    (abs_add_le _ _).trans (add_le_add (pairCostBound _ _) (pairCostBound _ _))
  exact twoCosts d (h _ _) (h _ _)

theorem projectionBound (D : Patch) (v : C19Neighbor → ℝ)
    {J K : CubicSite → C19Neighbor → ℝ} (h : ∀ i d, |J i d| ≤ K i d) :
    |project J D v| ≤ project K D (fun d => |v d|) := by
  unfold project
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i d) (abs_nonneg _)

def squareCost (q : History) (D : Patch) (v : C19Neighbor → ℝ) (n : ℕ) :=
  project (bondCost (forceCost q (n+2))) D (fun d => |v d|) +
    2 * project (bondCost (fieldCost q (n+3))) D (fun d => |v d|)

theorem costBound (q : History) (D : Patch) (v : C19Neighbor → ℝ) (n : ℕ) :
    |outstanding q D v n| ≤ squareCost q D v n ∧
    |halfScreen q D v (n+3)| ≤ squareCost q D v n := by
  have a := projectionBound D v (mixedBound q (n+2))
  have b := projectionBound D v (directBound q (n+3))
  unfold outstanding coupledAt squareCost
  change |_ + 2 * project (halfLink q (n+3)) D v| ≤ _ ∧ |project (halfLink q (n+3)) D v| ≤ _
  constructor
  · refine (abs_add_le _ _).trans (add_le_add a ?_)
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left b (by norm_num)
  · linarith only [b,(abs_nonneg _).trans a,abs_nonneg (project (halfLink q (n+3)) D v)]

end LightDeflection.Dynamic
