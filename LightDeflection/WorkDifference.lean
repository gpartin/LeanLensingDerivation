import LightDeflection.AllSites
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- First two terms keep one factor at its reference value. -/
def oneChange (a b c d : ℂ) := dotR (a-c) d + dotR c (b-d)
def bothCost (a b c d : ℂ) := pairCost (a-c) (b-d)

theorem workError (a b c d : ℂ) :
    |dotR a b - dotR c d - oneChange a b c d| ≤ bothCost a b c d := by
  have h : dotR a b - dotR c d - oneChange a b c d = dotR (a-c) (b-d) := by
    simp [oneChange,dotR,Complex.mul_re]
    ring
  rw [h]
  exact pairCostBound _ _

abbrev FeedOp := ℂ → ℂ → ℂ → ℂ → ℝ

def feedPair (f : FeedOp) (q r : History) (n : ℕ) (i j : CubicSite) :=
  f (pullC (q (n+1)) i j 0) (dc q n i 0) (pullC (r (n+1)) i j 0) (dc r n i 0) +
  f (pullP (q (n+1)) i j 0) (dp q n i 0) (pullP (r (n+1)) i j 0) (dp r n i 0)

def responseLink (q r : History) (n : ℕ) (i : CubicSite) (d : C19Neighbor) :=
  c19Weight d * (feedPair oneChange q r n i (nb i d) -
    feedPair oneChange q r n (nb i d) i) / 2

theorem feedError (q r : History) (n : ℕ) (i j : CubicSite) :
    |feed q n 0 i j - feed r n 0 i j - feedPair oneChange q r n i j| ≤
      feedPair bothCost q r n i j := by
  rw [feed,feed,feedPair,feedPair,add_sub_add_comm,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (workError _ _ _ _) (workError _ _ _ _))

theorem currentError (q r : History) (n : ℕ) (i : CubicSite) (d : C19Neighbor) :
    |current q n 0 i d - current r n 0 i d - responseLink q r n i d| ≤
      bondCost (feedPair bothCost q r n) i d := by
  let E := fun x y => feed q n 0 x y - feed r n 0 x y - feedPair oneChange q r n x y
  have h : current q n 0 i d - current r n 0 i d - responseLink q r n i d =
      c19Weight d * (E i (nb i d) - E (nb i d) i)/2 := by
    unfold current responseLink E
    ring
  have w : 0 ≤ c19Weight d := by unfold c19Weight; split <;> norm_num
  rw [h,abs_div,abs_mul,abs_of_nonneg w,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((abs_sub _ _).trans (add_le_add (feedError _ _ _ _ _) (feedError _ _ _ _ _))) w)
    (by norm_num)

def responseAt (q r : History) (D : Patch) (v : C19Neighbor → ℝ) (n : ℕ) :=
  project (responseLink q r n) D v
def errorAt (q r : History) (D : Patch) (v : C19Neighbor → ℝ) (n : ℕ) :=
  project (bondCost (feedPair bothCost q r n)) D (fun d => |v d|)

theorem stepError (q r : History) (D : Patch) (v : C19Neighbor → ℝ) (n : ℕ) :
    |(∑ i ∈ D, reading q n 0 i v) - (∑ i ∈ D, reading r n 0 i v) -
      responseAt q r D v n| ≤ errorAt q r D v n := by
  have p := projectionBound D v (currentError q r n)
  simpa only [project,mul_sub,Finset.sum_sub_distrib,reading,responseAt,errorAt] using p

end LightDeflection.Dynamic
