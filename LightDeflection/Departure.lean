import LightDeflection.TwoRelease
import LightDeflection.Clearance
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology


variable {q r : History} {j : CubicSite} {s : ℝ} {u : ℂ}

/-- No absolute time sum, decay rate, or weak-limit interchange.
Only the local endpoint needs to clear. -/
theorem departureIff (t : Starting q j s u) (hb : Bath (Stage2.history s))
    (gone : Clears q (screen j)) (T : ℝ) :
    passed q (screen j) sideways T ↔
    Tendsto (after q j) atTop (𝓝 (threshold q j - T)) := by
  have z := (tendsto_add_atTop_iff_nat 2).mpr (clearedBalance gone (lateral j))
  have p := (z.const_mul 2).const_add (threshold q j)
  rw [mul_zero,add_zero] at p
  rw [passed,← tendsto_add_atTop_iff_nat 2]
  constructor
  · intro h
    apply (p.sub h).congr
    intro n
    simp only [clearingLaw t hb n,sub_sub_cancel]
  · intro h
    have k := p.sub h
    rw [sub_sub_cancel] at k
    exact k.congr (fun n => (clearingLaw t hb n).symm)

theorem reversalLimit (pair : Paired q r j) (a : Clears q (screen j)) (b : Clears r (screen j))
    {T U : ℝ} (x : passed q (screen j) sideways T) (y : passed r (screen j) sideways U) :
    Tendsto (fun N => after r j N - after q j N) atTop (𝓝 (T-U)) := by
  have z := ((clearedBalance a (lateral j)).sub (clearedBalance b (lateral j))).const_mul 2
  rw [sub_zero,mul_zero] at z
  unfold passed at x y
  have p := (tendsto_add_atTop_iff_nat 2).mpr ((x.sub y).sub z)
  rw [sub_zero] at p
  apply p.congr
  intro N
  rw [pair.2.2.2.2 N]
  ring

private theorem turnTest {a b l s : ℝ} (p : 0 < s) (lt : b < a) :
    ((a-l)/s < 0 ↔ a < l) ∧ (l ≤ b → 0 < (a-l)/s) := by
  constructor
  · rw [div_lt_iff₀ p,zero_mul,sub_neg]
  · exact fun le => div_pos (sub_pos.mpr (le.trans_lt lt)) p

set_option maxHeartbeats 1000000 in
theorem persistence (t : Starting q j s u) (hb : Bath (Stage2.history s))
    (pair : Paired q r j) (gone : Clears q (screen j)) {L S : ℝ}
    (late : Tendsto (after q j) atTop (𝓝 L))
    (forwardTotal : passed q (screen j) forward S) (lit : 0 < S) :
    let T := threshold q j - L
    passed q (screen j) sideways T ∧
    Tendsto (fun N => window q (screen j) N 0 sideways / window q (screen j) N 0 forward)
      atTop (𝓝 (T/S)) ∧
    (T/S < 0 ↔ threshold q j < L) ∧
    (L ≤ 3 * (-earlyTurn q j) → 0 < T/S) := by
  intro T
  have p : passed q (screen j) sideways T := by
    unfold T
    rw [departureIff t hb gone,sub_sub_cancel]
    exact late
  refine ⟨p,?_,turnTest (a:=threshold q j) (b:=3 * (-earlyTurn q j)) (l:=L) lit pair.2.2.2.1⟩
  · unfold passed at p forwardTotal
    exact p.div forwardTotal lit.ne'

end LightDeflection.Dynamic
