import LightDeflection.WakePower
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def unforcedPart (q : History) (k : ℕ) (i : CubicSite) :=
  let x := q (k+1)
  along (x.chi i 2) (x.psi i 2)
    ((alpha+star alpha)*x.chi i 0-(q k).chi i 0)
    ((beta+star beta)*x.psi i 0-(q k).psi i 0)

theorem baseIdentity (n k : ℕ) (i : CubicSite) :
    let q := planeHistory n
    let x := q (k+1)
    along (x.chi i 2) (x.psi i 2) (plainC q k i) (plainP q k i) =
      unforcedPart q k i + freeSum x i := by
  intro q x
  unfold x
  simp only [plainC,plainP,along,unforcedPart,freeSum,residualKick,springC]
  ring

theorem forceProjection (n k : ℕ) (i : CubicSite) :
    let x := planeHistory n (k+1)
    Complex.normSq (freeSum x i) +
      Complex.normSq (crossPart (x.chi i 2) (x.psi i 2) (chiDrive x i) (psiDrive x i)) =
      axialMass (x.chi i 2) (x.psi i 2) *
        (Complex.normSq (chiDrive x i) + Complex.normSq (psiDrive x i)) := by
  intro x
  have g := planarRun n (k+1) (depth i)
  rw [← removeArea x i g.1 g.2]
  exact channelSquares _ _ _ _

theorem bestPossible (r p a b : ℂ) :
    ∃ t : ℂ, Complex.normSq (a+star p*t) + Complex.normSq (b-star r*t) =
      basePower r p a b := by
  refine ⟨-crossPart r p a b / (axialMass r p : ℂ),?_⟩
  rw [splitSquares,sidePower]
  by_cases h : axialMass r p = 0
  · simp [h]
  have u : (axialMass r p : ℂ) ≠ 0 := by exact_mod_cast h
  rw [mul_div_cancel₀ _ u,add_neg_cancel,map_zero,zero_div,add_zero]

end LightDeflection.Receiver
