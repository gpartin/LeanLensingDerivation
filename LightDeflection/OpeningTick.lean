import LightDeflection.EndMesh
import LightDeflection.ContactClock
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

open LeanEinstein.Stage2
open scoped LeanEinstein.Stage2

theorem initialShare (n m : ℕ) (hm : 0 < m) (h : m ≤ 2*n) :
    clockTail (testShot 76 n) m (76*n) 0 ≤ 1 := by
  have w := (abs_le.mp (clockAtLead n m hm h)).2
  have g : firstGap < 1/10 := by
    change (1/19:ℝ)*(χref/19) < 1/10
    norm_num
  have a : tickPart (testShot 76 n) m 0 ≤ 1 := by
    linarith only [w,g, pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/20) (by norm_num) (n:=m)]
  have f := fractionBounds (testShot 76 n) hm (by omega : m ≤ 76*n) 0
  exact (mul_le_of_le_one_left f.1 a).trans f.2

theorem openingBound (n : ℕ) (hn : 0 < n) : |tickDiff n 0| ≤ 1 := by
  unfold tickDiff
  apply abs_sub_le_iff.mpr
  constructor
  · exact (sub_le_self _ (nonnegativeTick ..)).trans (initialShare n _ (by omega) le_rfl)
  · exact (sub_le_self _ (nonnegativeTick ..)).trans (initialShare n _ hn (by omega))

theorem openingAdverse :
    Tendsto (fun n => pitchStep n * max 0 (-tickDiff n 0)) atTop (𝓝 0) := by
  have u : Tendsto pitchStep atTop (𝓝 0) := PulseSpeed.meshSmall.mono_right nhdsWithin_le_nhds
  apply squeeze_zero' _ _ u
  · exact Eventually.of_forall fun n => mul_nonneg
      (by unfold pitchStep PulseSpeed.mesh; positivity) (le_max_left _ _)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact mul_le_of_le_one_right (by unfold pitchStep PulseSpeed.mesh; positivity)
    (max_le zero_le_one ((neg_le_abs _).trans (openingBound n hn)))


theorem openingMesh (n r : ℕ) (hn : 0 < n) (hr : 0 < r) :
    pitchStep (n*r) * (∑ k ∈ Finset.range (min n r), meshPart n r k) ≤
    2 * pitchStep r := by
  have h : |tickDiff n 0 - tickDiff r 0| ≤ 2 := by
    linarith only [abs_sub (tickDiff n 0) (tickDiff r 0),openingBound n hn,openingBound r hr]
  have s : (∑ k ∈ Finset.range (min n r), meshPart n r k) ≤ ∑ _k ∈ Finset.range n, (2:ℝ) := by
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (min_le_left n r)) (fun _ _ _ => by norm_num : ∀ i ∈ Finset.range n, i ∉ Finset.range (min n r) → (0:ℝ) ≤ 2))
    apply Finset.sum_le_sum
    intro k hk
    obtain ⟨a,b⟩ := lt_min_iff.mp (Finset.mem_range.mp hk)
    rw [meshPart,Nat.div_eq_of_lt b,Nat.div_eq_of_lt a]
    exact h
  apply (mul_le_mul_of_nonneg_left s
    (by unfold pitchStep PulseSpeed.mesh; positivity : 0 ≤ pitchStep (n*r))).trans
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  unfold pitchStep PulseSpeed.mesh
  push_cast
  field_simp
  linarith

end LightDeflection.Receiver
