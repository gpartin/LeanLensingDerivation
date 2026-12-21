import LightDeflection.ForceTotals
import LightDeflection.ForceDecay
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

def driveWeight (D n m : ℕ) :=
  pitchStep n * trailMass (testShot D n) m (D*n)

def sustained (f : ℕ → ℝ) := ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ε ≤ f n

theorem scaledPair (D n m : ℕ) (hm : 0 < m) (h : m ≤ 2*n) (le : m ≤ D*n) :
    afterAt D n m ≤ 13 * (driveWeight D n m + noise D n m) ∧
    driveWeight D n m ≤ 48 * afterAt D n m +
      24 * (collectedAt D n m - afterAt D n m) + 3 * noise D n m := by
  have s : 0 ≤ pitchStep n := by unfold pitchStep PulseSpeed.mesh; positivity
  obtain ⟨a,b⟩ := massBounds (testShot D n) m (D*n) hm le
  rw [splitWeight D n m h le,lateEq D n m h le]
  unfold driveWeight noise
  constructor
  · linarith only [mul_le_mul_of_nonneg_left a s]
  · linarith only [mul_le_mul_of_nonneg_left b s]

theorem forceIff (D : ℕ) (hd : 2 ≤ D) (m : ℕ → ℕ) (r : ∀ n, n ≤ m n ∧ m n ≤ 2*n) :
    sustained (fun n => afterAt D n (m n)) ↔ sustained (fun n => driveWeight D n (m n)) := by
  have t := noiseGone D m fun n => (r n).1
  have u := prefixGone D hd m r
  constructor
  · rintro ⟨ε,he,f⟩
    refine ⟨ε / 26,by positivity,?_⟩
    filter_upwards [f,eventually_gt_atTop (0:ℕ),
      t.eventually (gt_mem_nhds (show 0 < ε/26 by positivity))] with n p hn a
    have h := scaledPair D n _ (hn.trans_le (r n).1) (r n).2
      ((r n).2.trans (Nat.mul_le_mul_right n hd))
    change noise D n (m n) < ε/26 at a
    linarith only [h.1,p,a]
  · rintro ⟨ε,he,f⟩
    refine ⟨ε / 96,by positivity,?_⟩
    filter_upwards [f,eventually_gt_atTop (0:ℕ),
      t.eventually (gt_mem_nhds (show 0 < ε/12 by positivity)),
      u.eventually (gt_mem_nhds (show 0 < ε/96 by positivity))] with n p hn a b
    have h := scaledPair D n _ (hn.trans_le (r n).1) (r n).2
      ((r n).2.trans (Nat.mul_le_mul_right n hd))
    change noise D n (m n) < ε/12 at a
    change collectedAt D n (m n) - afterAt D n (m n) < ε/96 at b
    linarith only [h.2,p,a,b]

end LightDeflection.Receiver
