import LightDeflection.WeakPassage

/-! Mirror comparison for the component-0 V1 screen. The reflected history
is a reindexing of the measured fields, not a second physical solution. -/
noncomputable section
namespace LightDeflection.Dynamic.Screen
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

def swap (j : CubicSite) (q : History) : History := fun n => viewed (lateral j) (q n)

theorem flipBack (j : CubicSite) (q : History) : swap j (swap j q) = q := by
  funext n
  unfold swap viewed
  simp only [Function.comp_def,twice]

private theorem oneSwap (a b c d : ℂ) :
    oneChange a b c d - oneChange c d a b = 2 * (dotR a b - dotR c d) := by
  simp [oneChange,dotR,Complex.mul_re]
  ring

private theorem twoFeeds (q r : History) (n : ℕ) (i k : CubicSite) :
    feedPair oneChange q r n i k - feedPair oneChange r q n i k =
      2 * (feed q n 0 i k - feed r n 0 i k) := by
  rw [feedPair,feedPair,add_sub_add_comm,oneSwap,oneSwap,feed,feed]
  ring

private theorem twoLinks (q r : History) (n : ℕ) (i : CubicSite) (d : C19Neighbor) :
    responseLink q r n i d - responseLink r q n i d =
      2 * (current q n 0 i d - current r n 0 i d) := by
  unfold responseLink current
  rw [← sub_div,← mul_sub,sub_sub_sub_comm,twoFeeds,twoFeeds]
  ring

def tickSide (q : History) (j : CubicSite) (n : ℕ) :=
  ∑ i ∈ screen j, reading q n 0 i sideways

private theorem skewProject (j : CubicSite) (f g : CubicSite → C19Neighbor → ℝ)
    (eq : ∀ i d, f i d = g (mirror (lateral j) i) (flipDir d)) :
    project f (screen j) sideways = -project g (screen j) sideways := by
  have sign (d) : sideways d = -sideways (flipDir d) := by
    have h : c19Coord 1 (flipDir d) = c19Coord 2 d ∧ c19Coord 2 (flipDir d) = c19Coord 1 d := by
      revert d; decide
    rw [sideways,sideways,h.1,h.2]; ring
  unfold project
  conv_rhs => rw [← mirrorScreen j,reflected,Finset.sum_image
    (Function.Involutive.injective (twice (lateral j))).injOn,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_neg_distrib]
  apply Fintype.sum_equiv flipDir
  intro d
  rw [eq,sign d,neg_mul]

theorem tickFlip (q : History) (j : CubicSite) (n : ℕ) :
    tickSide (swap j q) j n = -tickSide q j n :=
  skewProject j (current (swap j q) n 0) (current q n 0)
    (currentMirror (b:=lateral j) (fun _ => rfl) n 0)

private theorem responseFlip (q r : History) (j : CubicSite) (n : ℕ) :
    responseAt (swap j q) (swap j r) (screen j) sideways n =
      -responseAt q r (screen j) sideways n := by
  apply skewProject
  intro i d
  rw [responseLink,responseLink,keepWeight,← mirroredNeighbor]
  rfl

/-- The two-factor remainder cancels exactly at every tick, even at
finite source strength. The sign is for reflected minus actual inputs. -/
theorem pairedResponse (q : History) (j : CubicSite) (n : ℕ) :
    responseAt (swap j q) q (screen j) sideways n = -2 * tickSide q j n := by
  have h := responseFlip q (swap j q) j n
  rw [flipBack] at h
  have diff : responseAt (swap j q) q (screen j) sideways n -
      responseAt q (swap j q) (screen j) sideways n =
      2 * (tickSide (swap j q) j n - tickSide q j n) := by
    unfold responseAt project tickSide reading
    simp only [← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro d _
    rw [← mul_sub,twoLinks]
    ring
  rw [tickFlip] at diff
  linarith only [h,diff]

/-- Only simultaneous asymmetry and activity need control. -/
def overlapCost (q : History) (j : CubicSite) (n : ℕ) :=
  Real.sqrt (errors (swap j q) q j n * referenceSeries q j n)

theorem stepBound (q : History) (j : CubicSite) (n : ℕ) :
    |tickSide q j (n+2)| ≤ overlapCost q j n := by
  have h := optimizeScale (P:=responseAt (swap j q) q (screen j) sideways (n+2))
    (E:=errors (swap j q) q j n) (referenceNonneg q j n)
    (scaledResponse (swap j q) q (screen j) sideways (n+2))
  rw [pairedResponse,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  exact le_of_mul_le_mul_left h (by norm_num : (0:ℝ)<2)

def late (q : History) (j : CubicSite) (n : ℕ) := tickSide q j (n+2)

theorem through (q : History) (j : CubicSite) (N : ℕ) :
    window q (screen j) (N+2) 0 sideways = earlyTurn q j + ∑ n ∈ Finset.range N, late q j n :=
  windowLate q j N

theorem noResidual (q : History) (j : CubicSite) (N : ℕ) :
    responseTotal (swap j q) q j N =
      -2 * (window q (screen j) (N+2) 0 sideways - earlyTurn q j) := by
  rw [through,add_sub_cancel_left,responseTotal,lateSum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => pairedResponse q j (n+2)

private theorem negStart {a b : ℝ} (h : 0 ≤ a + b) : -a ≤ b := by linarith
private theorem negEnd {a b : ℝ} (h : b < -a) : a + b < 0 := by linarith

theorem reversalFloor (q : History) (j : CubicSite) (N : ℕ)
    (reversed : 0 ≤ window q (screen j) (N+2) 0 sideways) :
    -earlyTurn q j ≤ ∑ n ∈ Finset.range N, overlapCost q j n := by
  rw [through] at reversed
  exact (negStart reversed).trans
    (Finset.sum_le_sum fun n _ => (le_abs_self _).trans (stepBound q j n))

theorem lateSummable (q : History) (j : CubicSite)
    (h : Summable (overlapCost q j)) : Summable (late q j) :=
  h.of_norm_bounded fun n => by rw [Real.norm_eq_abs]; exact stepBound q j n

/-- Comparison uses only the current experiment. A bounded overlap sum
gives convergence even without a bound on the whole reference series. -/
theorem converges (q : History) (j : CubicSite)
    (h : Summable (overlapCost q j)) :
    passed q (screen j) sideways (earlyTurn q j + ∑' n, late q j n) := by
  have sm := lateSummable q j h
  apply (tendsto_add_atTop_iff_nat 2).mp
  exact (sm.hasSum.tendsto_sum_nat.const_add (earlyTurn q j)).congr'
    (Eventually.of_forall fun N => (through q j N).symm)

private theorem maxSum {f : ℕ → ℝ} (h : Summable f) :
    Summable (fun n => max (f n) 0) := by
  apply h.norm.of_norm_bounded
  intro n
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
  exact max_le (le_abs_self _) (abs_nonneg _)

private theorem upperSeries (f : ℕ → ℝ) (a : ℝ)
    (hf : Summable f) (hp : Summable (fun n => max (f n) 0))
    (g : (∑' n, max (f n) 0) < -a) :
    a + (∑' n, f n) < 0 ∧ ∀ N, a + (∑ n ∈ Finset.range N, f n) < 0 := by
  have le (n) : f n ≤ max (f n) 0 := le_max_left _ _
  constructor
  · exact negEnd (lt_of_le_of_lt (hf.tsum_le_tsum le hp) g)
  · intro N
    exact negEnd (lt_of_le_of_lt ((Finset.sum_le_sum (s:=Finset.range N) fun n _ => le n).trans
      (hp.sum_le_tsum _ fun _ _ => le_max_right _ _)) g)

set_option maxHeartbeats 650000 in
/-- An asymmetry budget can ignore the entire inward part when testing
the sign. Convergence still needs separate justification. -/
theorem outwardTest (q : History) (j : CubicSite)
    (h : Summable (overlapCost q j))
    (gap : (∑' n, max (late q j n) 0) < -earlyTurn q j) :
    persistentSide q j := by
  have sm := lateSummable q j h
  have pos := maxSum sm
  have hneg := upperSeries (late q j) (earlyTurn q j) sm pos gap
  unfold persistentSide
  refine And.intro (Exists.intro (earlyTurn q j + ∑' n, late q j n) (And.intro (converges q j h) hneg.1)) ?_
  intro N
  rw [through]
  exact hneg.2 N

end LightDeflection.Dynamic.Screen
