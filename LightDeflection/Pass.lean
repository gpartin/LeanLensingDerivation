import LightDeflection.Flow
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- The initial record plus the already determined part of tick 2. -/
def carried (q : History) (D : Patch) (v : C19Neighbor → ℝ) :=
  window q D 2 0 v + halfScreen q D v 2

def passed (q : History) (D : Patch) (v : C19Neighbor → ℝ) (z : ℝ) :=
  Tendsto (fun N => window q D N 0 v) atTop (𝓝 z)

theorem passageIff (q : History) (D : Patch) (v : C19Neighbor → ℝ) (z : ℝ)
    (gone : Tendsto (halfScreen q D v) atTop (𝓝 0)) :
    passed q D v z ↔ Tendsto (fun N => ∑ n ∈ Finset.range N, outstanding q D v n)
      atTop (𝓝 (z - carried q D v)) := by
  have zero := (tendsto_add_atTop_iff_nat 2).mpr gone
  rw [passed,← tendsto_add_atTop_iff_nat 2]
  constructor
  · intro h
    have p := (h.add zero).sub_const (carried q D v)
    rw [add_zero] at p
    apply p.congr
    intro n
    rw [throughWindow q D v n,carried]
    ring
  · intro h
    have p := (h.const_add (carried q D v)).sub zero
    rw [sub_zero,add_sub_cancel] at p
    exact p.congr fun n => (throughWindow _ _ _ _).symm

theorem signedPassage (q : History) (D : Patch) (v : C19Neighbor → ℝ)
    (gone : Tendsto (halfScreen q D v) atTop (𝓝 0))
    (h : Summable (outstanding q D v)) :
    passed q D v (carried q D v + ∑' n, outstanding q D v n) := by
  rw [passageIff q D v _ gone,add_sub_cancel_left]
  exact h.hasSum.tendsto_sum_nat

theorem cleared (q : History) (D : Patch) (T S : ℝ)
    (ht : passed q D sideways T) (hs : passed q D forward S) (hp : 0 < S) (hn : T < 0) :
    Tendsto (fun N => window q D N 0 sideways / window q D N 0 forward) atTop (𝓝 (T/S)) ∧
    T/S < 0 ∧ ∀ᶠ N in atTop, 0 < window q D N 0 forward ∧ window q D N 0 sideways < 0 := by
  unfold passed at ht hs
  exact ⟨ht.div hs hp.ne',div_neg_of_neg_of_pos hn hp,
    (hs.eventually (lt_mem_nhds hp)).and (ht.eventually (gt_mem_nhds hn))⟩

private theorem earlyBoost (q : History) (D : Patch)
    (a : window q D 2 0 sideways < 0) (b : halfScreen q D sideways 2 < 0) :
    carried q D sideways < window q D 2 0 sideways ∧
    0 < -window q D 2 0 sideways ∧ -window q D 2 0 sideways < -carried q D sideways := by
  unfold carried
  exact ⟨by linarith,by linarith,by linarith⟩

set_option maxHeartbeats 900000 in
theorem largerMargin (a : Launch) (e : ℝ) {A : Patch} {j : CubicSite}
    (h : isolated A j) (hj : 2 ≤ lateral j) :
    ∀ᶠ s : ℝ in 𝓝[>] 0,
    0 < -monitor a e A j sideways s ∧
    -monitor a e A j sideways s < -carried (runHead a e A j s) (screen j) sideways := by
  filter_upwards [(inward a e h hj).2.2,echoSign a e h hj] with s ht he
  have r := ht.2.1
  rw [monitor,transverseOnly] at r ⊢
  exact (earlyBoost _ _ r he).2

end LightDeflection.Dynamic
