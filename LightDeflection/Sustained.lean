import LightDeflection.AllTimes
import LightDeflection.ReversalFloor
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable {q r : History} {j : CubicSite} {E R : ℝ}

theorem strictInward {x y z : ℝ} (a : |x-y| ≤ z) (b : z < -y) : x < 0 :=
  by linarith only [(abs_le.mp a).2,b]

private theorem strictForward {x y z : ℝ} (a : |x-y| ≤ z) (b : z < y) : 0 < x :=
  by linarith only [(abs_le.mp a).1,b]

private theorem thresholdScalar {x y e b : ℝ} (a : 0 ≤ e) (c : 0 ≤ b)
    (k : |x-y| ≤ loss e b) (n : y < 0) (h : 0 ≤ x) : floorCost (-y) b ≤ e := by
  exact le_of_not_gt (fun p => (not_lt_of_ge h)
    (strictInward k ((lossFloor a c (neg_pos.mpr n)).mpr p)))

theorem errorPositive (q r : History) (j : CubicSite) (N : ℕ) :
    0 ≤ errorTotal q r j N := by
  change 0 ≤ ∑ n ∈ Finset.range N, errors q r j n
  exact Finset.sum_nonneg fun n _ => penaltyNonneg q r j n

theorem basePositive (r : History) (j : CubicSite) (N : ℕ) :
    0 ≤ referenceTotal r j N := Finset.sum_nonneg fun n _ => referenceNonneg r j n

/-- Every nonnegative reading on the inward side of the sign test
requires this much accumulated change, for every finite horizon. -/
theorem reversalRequires (hr : balanced r j) (N : ℕ) :
    earlyTurn q j < 0 → 0 ≤ window q (screen j) (N+2) 0 sideways →
      floorCost (-earlyTurn q j) (referenceTotal r j N) ≤ errorTotal q r j N :=
  thresholdScalar (x:=window q (screen j) (N+2) 0 sideways) (y:=earlyTurn q j)
    (e:=errorTotal q r j N) (b:=referenceTotal r j N)
    (errorPositive q r j N) (basePositive r j N) (finiteDrift q hr N)

def persistentSide (q : History) (j : CubicSite) : Prop :=
  (∃ T, passed q (screen j) sideways T ∧ T < 0) ∧
  ∀ N, window q (screen j) (N+2) 0 sideways < 0

theorem uniformTurn (hr : balanced r j)
    (he : ∀ N, errorTotal q r j N ≤ E) (hb : ∀ N, referenceTotal r j N ≤ R)
    (small : loss E R < -earlyTurn q j) : persistentSide q j := by
  obtain ⟨⟨T,t,k⟩,h⟩ := everyCutoff hr he hb
  have n (x : ℝ) (a : |x - earlyTurn q j| ≤ loss E R) : x < 0 := by
    linarith only [(abs_le.mp a).2,small]
  exact ⟨⟨T,t,n _ k⟩,fun m => n _ (h m)⟩

theorem forwardBudget {D : Patch} (N : ℕ) (f : Summable (squareCost q D forward))
    (lit : (∑' n, squareCost q D forward (n+N)) < partialRecord q D forward N) :
    ∃ S, passed q D forward S ∧ 0 < S :=
  ⟨integrated q D forward,(energyEstimate f N).1,strictForward (energyEstimate f N).2 lit⟩

theorem sustainedRatio (p : persistentSide q j)
    (f : ∃ S, passed q (screen j) forward S ∧ 0 < S) :
    ∃ T S : ℝ, T / S < 0 ∧ 0 < S ∧
      Tendsto (fun m => window q (screen j) m 0 sideways / window q (screen j) m 0 forward)
        atTop (𝓝 (T/S)) := by
  obtain ⟨T,t,neg⟩ := p.1
  obtain ⟨S,s,pos⟩ := f
  have h := cleared q (screen j) T S t s pos neg
  exact ⟨T,S,h.2.1,pos,h.1⟩

end LightDeflection.Dynamic
