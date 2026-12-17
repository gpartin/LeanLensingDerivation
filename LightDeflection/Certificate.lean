import LightDeflection.FieldBound
import LightDeflection.Pass
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- At fixed source strength. No interchange of derivative and infinite time. -/
def integrated (q : History) (D : Patch) (v : C19Neighbor → ℝ) :=
  carried q D v + ∑' n, outstanding q D v n

def partialRecord (q : History) (D : Patch) (v : C19Neighbor → ℝ) (N : ℕ) :=
  window q D (N+2) 0 v + halfScreen q D v (N+2)

theorem energyEstimate {q : History} {D : Patch} {v : C19Neighbor → ℝ}
    (h : Summable (squareCost q D v)) (N : ℕ) :
    passed q D v (integrated q D v) ∧
    |integrated q D v - partialRecord q D v N| ≤ ∑' n, squareCost q D v (n+N) := by
  have b (n) : ‖outstanding q D v n‖ ≤ squareCost q D v n := (costBound q D v n).1
  have total := h.of_norm_bounded b
  have endSmall : Tendsto (halfScreen q D v) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 3]
    exact squeeze_zero_norm (fun n => (costBound q D v n).2) h.tendsto_atTop_zero
  refine ⟨signedPassage q D v endSmall total,?_⟩
  rw [partialRecord,throughWindow q D v N,sub_add_cancel,integrated,
    ← total.sum_add_tsum_nat_add N,carried,← add_assoc,add_sub_cancel_left,← Real.norm_eq_abs]
  have ht := (summable_nat_add_iff N).mpr h
  have sn := (ht.of_norm_bounded (fun n => b (n+N))).norm
  exact (norm_tsum_le_tsum_norm sn).trans (sn.tsum_le_tsum (fun n => b (n+N)) ht)

theorem fullDirection {q : History} {D : Patch} (N : ℕ)
    (t : Summable (squareCost q D sideways)) (s : Summable (squareCost q D forward))
    (light : (∑' n, squareCost q D forward (n+N)) < partialRecord q D forward N)
    (inwardEnough : (∑' n, squareCost q D sideways (n+N)) < -partialRecord q D sideways N) :
    let T := integrated q D sideways
    let S := integrated q D forward
    0 < S ∧ T < 0 ∧ T/S < 0 ∧
    Tendsto (fun m => window q D m 0 sideways / window q D m 0 forward) atTop (𝓝 (T/S)) ∧
    ∀ᶠ m in atTop, 0 < window q D m 0 forward ∧ window q D m 0 sideways < 0 := by
  intro T S
  have a := energyEstimate t N
  have b := energyEstimate s N
  have lit : 0 < S := by unfold S; linarith only [light,(abs_le.mp b.2).1]
  have neg : T < 0 := by unfold T; linarith only [inwardEnough,(abs_le.mp a.2).2]
  have p := cleared q D T S a.1 b.1 lit neg
  exact ⟨lit,neg,p.2.1,p.1,p.2.2⟩

end LightDeflection.Dynamic
