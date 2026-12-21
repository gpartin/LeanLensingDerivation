import LightDeflection.GlobalCurrent
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

abbrev Coordinate := CubicSite → ℝ

def alongAxis : Axis := fun d => rise d
def ahead (j : CubicSite) : Coordinate := fun i => (depth i : ℝ) - depth j
def inwardAxis (j : CubicSite) : Coordinate := fun i => -arm (lateral j) i

def measures (r : Coordinate) (a : Axis) := ∀ i d, r (nb i d) - r i = a d

theorem measureAhead (j : CubicSite) : measures (ahead j) alongAxis := by
  intro i d
  simp only [ahead,alongAxis,stepDepth,rise,Int.cast_add]
  ring

theorem measureInward (j : CubicSite) : measures (inwardAxis j) sideways := by
  intro i d
  rw [inwardAxis,inwardAxis,armStep (lateral j) i d]
  ring

variable (j : CubicSite) (s : ℝ) (r : Coordinate) (a : Axis)

def firstMoment (n : ℕ) :=
  ∑ i ∈ cloud j n, r i * Carrier.energy (lit (setup j) s) n i

def workMoment (n : ℕ) :=
  ∑ i ∈ cloud j (n+1), r i * Carrier.exchange (lit (setup j) s) n i

theorem projectFlow (h : measures r a) (n : ℕ) :
    (∑ i ∈ cloud j (n+1), r i * ∑ d, Carrier.flow (lit (setup j) s) n i d) =
      momentum j s a n + momentum j s a (n+1) := by
  let F : Bond := Carrier.flow (lit (setup j) s) n
  let w : Bond := fun i d => (r i + r (nb i d))/2
  let D := cloud j (n+1)
  have even : evenBond w := by
    intro i d
    simp only [w,reverseSite,add_comm]
  have rev : ∀ i d, F (nb i d) (c19Reverse d) = -F i d := Carrier.reverse _ _
  have z := bondInterior rev even D
  rw [interior,Finset.sum_filter,Finset.sum_product] at z
  rw [← integratedCurrent]
  refine Eq.trans ?_ (show (∑ i ∈ D, ∑ d, -(a d * F i d)/2) +
    (∑ i ∈ D, ∑ d, if nb i d ∈ D then w i d * F i d else 0) =
    (∑ i ∈ D, ∑ d, -(a d * F i d)/2) by rw [z,add_zero])
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro d _
  change r i * F i d = _
  split
  · rw [← h i d]
    unfold w
    ring
  next hn =>
    have off : F (nb i d) (c19Reverse d) = 0 :=
      Carrier.offFlow (setup j) s (N:=n+1) hn (Nat.lt_succ_self n) _
    rw [rev,neg_eq_zero] at off
    simp [off]

theorem centroidStep (h : measures r a) (n : ℕ) :
    firstMoment j s r (n+1) - firstMoment j s r n =
    workMoment j s r n + (momentum j s a n + momentum j s a (n+1)) := by
  have wide : firstMoment j s r n =
      ∑ i ∈ cloud j (n+1), r i * Carrier.energy (lit (setup j) s) n i := by
    apply Finset.sum_subset (reachMono (tandem j) (show n+1 ≤ n+2 by omega))
    intro i _ hi
    rw [Carrier.offEnergy (setup j) s hi,mul_zero]
  rw [wide,firstMoment,workMoment,← projectFlow j s r a h,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have free : Stage1.FreelyEvolves Wave.tick (lit (setup j) s) := launched _ _ _ _ _
  rw [← mul_sub,Carrier.balance free,mul_add]

end LightDeflection.Dynamic.Flyby.Modes
