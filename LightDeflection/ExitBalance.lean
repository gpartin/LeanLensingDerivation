import LightDeflection.Departure
import LightDeflection.Entire
import LightDeflection.Changing
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology


/-- Spatial moment with the direct chi interaction eliminated from the bulk. -/
def changingMoment (q : History) (b : ℤ) (D : Patch) (n : ℕ) :=
  ∑ i ∈ D, arm b i * pump (q n) (q (n+1)) i

theorem fieldBalance (a : Launch) (e : ℝ) (A : Patch) (c : ℤ) (s : ℝ) (b : ℤ) (N : ℕ) :
    let D := reach A N
    let q := packet a e A c s
    window q D N 0 sideways = 2 * (balanceMoment q b D N - balanceMoment q b D 0 -
      ∑ n ∈ Finset.range N, changingMoment q b D n) := by
  simpa only [changingMoment,driftChanges] using entirePulse a e A c s b N

variable {q : History} {j : CubicSite} {s : ℝ} {u : ℂ}

def edgeSum (q : History) (j : CubicSite) (N : ℕ) :=
  ∑ n ∈ Finset.range N, boundaryMoment q (lateral j) (screen j) (n+2)
def changeSum (q : History) (j : CubicSite) (N : ℕ) :=
  ∑ n ∈ Finset.range N, changingMoment q (lateral j) (screen j) (n+2)

theorem lateSplit (q : History) (j : CubicSite) (N : ℕ) :
    after q j N = edgeSum q j N + 2 * changeSum q j N := by
  simp only [after,crossingCost,edgeSum,changeSum,changingMoment,driftChanges,
    Finset.sum_add_distrib,Finset.mul_sum]

/-- A net transverse reading that survives the local pulse must be
accounted for by crossing links and changes in the coupled coefficients. -/
theorem clearedRecord (t : Starting q j s u) (hb : Bath (Stage2.history s))
    (gone : Clears q (screen j)) {B P : ℝ}
    (edge : Tendsto (edgeSum q j) atTop (𝓝 B))
    (change : Tendsto (changeSum q j) atTop (𝓝 P)) :
    passed q (screen j) sideways (threshold q j - (B + 2*P)) := by
  rw [departureIff t hb gone,sub_sub_cancel]
  exact (edge.add (change.const_mul 2)).congr fun n => (lateSplit q j n).symm

end LightDeflection.Dynamic
