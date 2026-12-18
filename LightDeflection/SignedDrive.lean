import LightDeflection.LateralDrive
import LightDeflection.SignedRemainder
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (j : CubicSite) (s : ℝ)

theorem halfBound (n : ℕ) : |sidewaysPair j s n| ≤ band j s n := by
  rw [← halfEq j s n n le_rfl,band]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [slab,strip,Finset.sum_filter]
  apply Finset.sum_le_sum
  intro i _
  split
  · rename_i h
    rw [bandWeight,ite_eq_left (by omega)]
    apply le_trans _ (le_mul_of_one_le_left (Carrier.positive _ _ _) (show 1 ≤ lever j i by
      simp [lever]))
    rw [Carrier.energy]
    refine le_add_of_nonneg_of_le (mul_nonneg (by norm_num) (Complex.normSq_nonneg _)) ?_
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro d _
    have p : 0 ≤ c19Weight d := by unfold c19Weight; split <;> norm_num
    have u : |sideways d| ≤ 2 := by
      have x : |skew d| ≤ 2 := (show ∀ d, |skew d| ≤ 2 by decide) d
      have y : |(skew d:ℝ)| ≤ 2 := by exact_mod_cast x
      have eq : sideways d = -(skew d:ℝ) := by simp [sideways,skew]
      rwa [eq,abs_neg]
    rw [halfSlice,abs_div,abs_neg,abs_mul,abs_mul,abs_of_nonneg p,
      abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ (by norm_num : (0:ℝ)<2),
      mul_comm _ (2:ℝ)]
    exact mul_le_mul u (mul_le_mul_of_nonneg_left (squareBound ..) p)
      (mul_nonneg p (abs_nonneg _)) (by norm_num)
  · exact mul_nonneg (bandPositive _ _) (Carrier.positive _ _ _)

/-- The signed record of the three physical drives. Its finite difference
from transport is an explicit endpoint, not discarded at infinity. -/
def forceRecord (n : ℕ) := -∑ k ∈ Finset.range n, (2*(k:ℝ)+1)*netDrive j s k

theorem signedLaw : Serial.Law (sidewaysPair j s) (inwardTransport j s) (forceRecord j s) := by
  have a (n) : inwardTransport j s (n+1) =
      inwardTransport j s n + sidewaysPair j s n + sidewaysPair j s (n+1) := by
    linarith only [transportPair j s n]
  refine ⟨a,?_⟩
  intro n
  induction n with
  | zero => simp [forceRecord,inwardTransport,drift,Carrier.across]
  | succ n ih =>
    rw [forceRecord,Finset.sum_range_succ,neg_add,← forceRecord,ih,← driveLaw,a]
    push_cast
    ring

theorem clearedPair (fade : Tendsto (band j s) atTop (𝓝 0)) :
    Tendsto (sidewaysPair j s) atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ fade
  exact Eventually.of_forall fun n => by rw [Real.norm_eq_abs]; exact halfBound j s n

theorem signedCap (fade : Tendsto (band j s) atTop (𝓝 0)) {N : ℕ} {a b : ℝ}
    (cap : ∀ n, N ≤ n → a ≤ forceRecord j s n ∧ forceRecord j s n ≤ b) :
    ∀ n, N ≤ n → a ≤ inwardTransport j s n ∧ inwardTransport j s n ≤ b := by
  intro n hn
  simpa only [mul_zero,sub_zero] using Serial.late (signedLaw j s) (clearedPair j s fade) n
    (fun k hk => cap k (hn.trans hk))

end LightDeflection.Dynamic.Flyby.Modes
