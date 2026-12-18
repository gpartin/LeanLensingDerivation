import LightDeflection.DirectLimit
import LightDeflection.ThirdTest
noncomputable section
namespace LightDeflection.Dynamic.Links
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

def mixedSum (q : History) (j : CubicSite) (N : ℕ) :=
  ∑ i ∈ Finset.range N, mixedAt q j i

private theorem budget {x y b a : ℝ} (gap : b < -x) (cap : y ≤ b) (pos : 0 ≤ a) :
    x+y-a < 0 := by linarith

private theorem centered (x y z : ℝ) : 2*x+y+z = z - (-x + -(x+y)) := by ring

attribute [local irreducible] window earlyTurn directAt impulseAt mixedAt screen

variable {q : History} {j : CubicSite}

theorem integrated (h : Stage1.FreelyEvolves Wave.tick q) (j : CubicSite) (n : ℕ) :
    window q (screen j) (n+2) 0 sideways = earlyTurn q j + mixedSum q j n -
      accumulated (fun k => -directAt q j k) n := by
  have hs (k) : Screen.late q j k =
      mixedAt q j k - (-directAt q j k + -directAt q j (k+1)) := by
    rw [readingStep h,impulseStep h]
    exact centered _ _ _
  simp only [Screen.through,hs,Finset.sum_sub_distrib,mixedSum,accumulated,add_sub_assoc]

private theorem noPass {x y : ℝ} (hu : x-y ≤ -y) : 0 ≤ -x := by linarith

private theorem delta {x y z : ℝ} (h : z = x+y) : -x - -z = y := by linarith

/-- This permits signed, oscillating impulses. No pointwise decay rate or
independent bound on the sum of absolute values is assumed. -/
theorem stays (h : Stage1.FreelyEvolves Wave.tick q)
    (fade : fadesHere q j) (L B m : ℝ)
    (direct : ∀ n, (∑ i ∈ Finset.range n, impulseAt q j i) ≤ -directAt q j 0)
    (weighted : ∀ n, (∑ i ∈ Finset.range n, (2*(i:ℝ)+1)*impulseAt q j i) ≤ L)
    (mixed : Tendsto (mixedSum q j) atTop (𝓝 m))
    (cap : ∀ n, mixedSum q j n ≤ B) (gap : B < -earlyTurn q j) :
    persistentSide q j := by
  have p (n) : 0 ≤ -directAt q j n := by
    have le := direct n
    rw [collected h] at le
    exact noPass le
  have id (k) : -directAt q j k - -directAt q j (k+1) = impulseAt q j k :=
    delta (impulseStep h j k)
  have lim : Tendsto (fun k => -directAt q j k) atTop (𝓝 0) := by
    simpa only [neg_zero] using (directGone j fade).neg
  obtain ⟨a,hit,nn⟩ := settled (fun k => -directAt q j k) L lim p (by
    intro n
    simp only [id]
    exact weighted n)
  constructor
  · refine ⟨earlyTurn q j + m - a,?_,budget gap (le_of_tendsto mixed
      (Eventually.of_forall cap)) nn⟩
    unfold passed
    apply (tendsto_add_atTop_iff_nat 2).mp
    exact ((mixed.const_add (earlyTurn q j)).sub hit).congr'
      (Eventually.of_forall fun n => (integrated h j n).symm)
  · intro n
    rw [integrated h]
    exact budget gap (cap n) (Finset.sum_nonneg fun i _ => add_nonneg (p i) (p _))

end LightDeflection.Dynamic.Links
