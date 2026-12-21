import LightDeflection.DriveHistory
import LightDeflection.ThirdBridge
noncomputable section
namespace LightDeflection.Dynamic.Links
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Projected force correction and area work after removing just the
three direct exchanges between reflected receivers at the third tick. -/
def other (q : History) (j : CubicSite) :=
  impulseAt q j 0 + mixedAt q j 0 - bridges q j

def fadesHere (q : History) (j : CubicSite) := ∀ i ∈ expand (screen j),
  Tendsto (fun n => (q n).chi i 0) atTop (𝓝 0)

private theorem cutoffMath (x y d m b : ℝ) :
    (2*y+d+m < 0 ↔ d+m-b < 2*(-y)-b) ∧
    (x+(2*y+d+m) < 0 ↔ d+m-b < -x+2*(-y)-b) := by
  constructor <;> constructor <;> intro a <;> linarith

private theorem cutoffCost (x y d m b : ℝ) (sh : Shares (-x) (-y)) (small : 1000*b < -y) :
    (0 ≤ 2*y+d+m → 100000*(d+m-b) > 109945*(-x)) ∧
    (0 ≤ x+(2*y+d+m) → 100000*(d+m-b) > 209945*(-x)) := by
  constructor <;> intro a <;> linarith only [a,sh.1,small]

attribute [local irreducible] window earlyTurn directAt bridges impulseAt mixedAt other screen

variable {q : History} {j : CubicSite}

theorem twoTests (h : Stage1.FreelyEvolves Wave.tick q) (j : CubicSite) :
    (Screen.late q j 0 < 0 ↔ other q j < 2*(-directAt q j 0)-bridges q j) ∧
    (window q (screen j) 3 0 sideways < 0 ↔
      other q j < -earlyTurn q j + 2*(-directAt q j 0)-bridges q j) := by
  rw [readingStep h,thirdWindow h,other]
  exact cutoffMath _ _ _ _ _

theorem thirdCost (h : Stage1.FreelyEvolves Wave.tick q)
    (sh : Shares (-earlyTurn q j) (-halfScreen q (screen j) sideways 2))
    (small : 1000*bridges q j < -halfScreen q (screen j) sideways 2) :
    (0 ≤ Screen.late q j 0 → 100000*other q j > 109945*(-earlyTurn q j)) ∧
    (0 ≤ window q (screen j) 3 0 sideways →
      100000*other q j > 209945*(-earlyTurn q j)) := by
  rw [readingStep h,thirdWindow h,other,directAt,zero_add]
  exact cutoffCost _ _ _ _ _ sh small

private theorem exceeds {a b : ℝ} (h : 1000*b < a) : 999*a < 1000*(a-b) := by linarith

/-- If the screen clears, all the projected changes except for the
identified third-tick exchanges must still supply more than 99.9% of Y. -/
theorem requiredChange (h : Stage1.FreelyEvolves Wave.tick q)
    (small : 1000*bridges q j < -halfScreen q (screen j) sideways 2)
    (fade : fadesHere q j) :
    ∀ᶠ N in atTop, 999*(-directAt q j 0) <
      1000*((∑ n ∈ Finset.range N, impulseAt q j n) - bridges q j) := by
  have k := ((forcedTotal h j fade).sub_const (bridges q j)).const_mul 1000
  apply k.eventually_const_lt
  apply exceeds
  rw [directAt,zero_add]
  exact small

theorem forLaunch (a : Launch) (e : ℝ) {A : Patch} (ha : isolated A j) (hj : 2 ≤ lateral j) :
    ∀ᶠ s : ℝ in 𝓝[>] 0,
      let q := runHead a e A j s
      ((0 ≤ Screen.late q j 0 → 100000*other q j > 109945*(-earlyTurn q j)) ∧
        (0 ≤ window q (screen j) 3 0 sideways →
          100000*other q j > 209945*(-earlyTurn q j))) ∧
      (fadesHere q j → ∀ᶠ N in atTop, 999*(-directAt q j 0) <
        1000*((∑ n ∈ Finset.range N, impulseAt q j n) - bridges q j)) := by
  filter_upwards [measuredShares a e ha hj,threeBridges a e ha hj] with s share br
  intro q
  have h : Stage1.FreelyEvolves Wave.tick q := (initial a e ha s).free
  exact ⟨thirdCost h share.1 br.2.2, requiredChange h br.2.2⟩

end LightDeflection.Dynamic.Links
