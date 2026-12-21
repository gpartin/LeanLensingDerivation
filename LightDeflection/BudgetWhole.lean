import LightDeflection.BudgetWork
noncomputable section
namespace LightDeflection.Receiver
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000
open LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LightDeflection.EntranceTiming
open LightDeflection.PulseSpeed

def extentLeft (n z : ℕ) := spanWidth (76*n) z
def upstreamSum (f : History → ℕ → CubicSite → ℝ) (n z k : ℕ) :=
  stack (fun y => f (planeHistory n) k (rep y)) (upstreamCut (76*n)) (extentLeft n z)

def earned (n z : ℕ) :=
  ∑ k ∈ Finset.range (76*n), upstreamSum jointWork n z k
def totalEarned (n z : ℕ) := earned n z + outerWork n z (76*n)
def totalHeld (n z : ℕ) :=
  upstreamSum jointEnergy n z (76*n) + outerHold n z (76*n)

theorem initialTransverse (n : ℕ) (i : CubicSite) :
    psiMotion (planeHistory n) 0 i = 0 := by
  have b (k : ℕ) (hk : k = 0 ∨ k = 1) : (planeHistory n k).psi i 0 = 0 := by
    have t : lineRun n k = slabInput n k := by rcases hk with rfl|rfl <;> rfl
    simp only [planeHistory,spread,Function.comp_apply,t,slabInput]
    split
    · rfl
    · exact (gravityAxial 0 k 0).2.2.1
  simp [psiMotion,Dynamic.kinetic,b 0 (.inl rfl),b 1 (.inr rfl)]

theorem earnedEq (n z : ℕ) :
    earned n z = supplied n z + upstreamSum psiMotion n z (76*n) := by
  have t (k) : upstreamSum jointWork n z k =
      stack (localSupply n k) (upstreamCut (76*n)) (extentLeft n z) +
      (upstreamSum psiMotion n z (k+1) - upstreamSum psiMotion n z k) := by
    unfold upstreamSum stack
    rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (combinedWork n k _).symm
  unfold earned
  simp_rw [t]
  rw [Finset.sum_add_distrib, Finset.sum_range_sub (upstreamSum psiMotion n z)]
  have h : upstreamSum psiMotion n z 0 = 0 := by simp [upstreamSum,stack,initialTransverse]
  rw [h,sub_zero]
  rfl

theorem combinedBudget (n z : ℕ) (hn : 0 < n) (hz : 3 ≤ z) :
    totalHeld n z - totalEarned n z = available n (76*n) := by
  have b : netCut n (76*n) z + retained n z - supplied n z = available n (76*n) :=
    exactBudget n _ _ hz
  have u : upstreamSum jointEnergy n z (76*n) =
      retained n z + upstreamSum psiMotion n z (76*n) := by
    unfold upstreamSum stack
    simp only [jointEnergy,Finset.sum_add_distrib]
    rfl
  rw [totalHeld,totalEarned,earnedEq,u,← b,outerBalance n z _ hn hz]
  ring

theorem wholePositive (n z : ℕ) : 0 ≤ totalHeld n z := by
  unfold totalHeld upstreamSum stack outerHold rowTotal
  exact add_nonneg (Finset.sum_nonneg fun _ _ => jointNonneg _ _ _)
    (Finset.sum_nonneg fun _ _ => jointNonneg _ _ _)

theorem withdrawalLimit {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z : ℕ, 3 ≤ z → -totalEarned n z < 10+ε := by
  filter_upwards [eventually_gt_atTop (0:ℕ),
    availableLimit.eventually (gt_mem_nhds (show (10:ℝ) < 10+ε by linarith))] with n hn u
  intro z hz
  change available n (76*n) < 10+ε at u
  linarith only [combinedBudget n z hn hz,wholePositive n z,u]

end LightDeflection.Receiver
