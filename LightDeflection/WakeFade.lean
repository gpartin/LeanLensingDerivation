import LightDeflection.WakeAccumulation
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def linkMinimum (n m : ℕ) :=
  ∑ k ∈ Finset.Ico m (76*n), 2 * Complex.normSq (valueAt n (k+2) (2*((k+1:ℕ):ℤ)))

theorem linkSum (n m : ℕ) (hn : 0 < n) (hm : m ≤ 2*n) :
    0 < linkMinimum n m ∧ linkMinimum n m ≤ storedSum n m := by
  constructor
  · exact Finset.sum_pos (fun k _ => mul_pos (by norm_num) (planeFirst n (k+1) hn))
      ⟨m,Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩⟩
  apply Finset.sum_le_sum
  intro k hk
  have h := (Finset.mem_Ico.mp hk).1
  exact (behindBalance n (2*m) (k+1) hn (by omega)).1

theorem linkEnvelope (n m : ℕ) (hn : 0 < n) (hm : n ≤ m) :
    pitchStep n * linkMinimum n m ≤ 152 * ((1/20:ℝ)^n)^2 := by
  have u (k : ℕ) (hk : k ∈ Finset.Ico m (76*n)) :
      2 * Complex.normSq (valueAt n (k+2) (2*((k+1:ℕ):ℤ))) ≤ 2 * ((1/20:ℝ)^n)^2 := by
    have l := (Finset.mem_Ico.mp hk).1
    exact mul_le_mul_of_nonneg_left ((planeLimit n (k+1) hn (by omega)).trans
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_of_le_one
        (by norm_num) (by norm_num) (by omega)) _)) (by norm_num)
  have e := Finset.sum_le_sum u
  rw [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul] at e
  have b : ((76*n-m:ℕ):ℝ) ≤ 76*(n:ℝ) := by exact_mod_cast Nat.sub_le (76*n) m
  have a := e.trans (mul_le_mul_of_nonneg_right b (by positivity))
  apply (mul_le_mul_of_nonneg_left a
    (by unfold pitchStep PulseSpeed.mesh; positivity : 0 ≤ pitchStep n)).trans
  have s := (scaledInterval 76 n hn).1
  linear_combination 152*((1/20:ℝ)^n)^2 * s

theorem linkFades (m : ℕ → ℕ) (r : ∀ n, n ≤ m n ∧ m n ≤ 2*n) :
    Tendsto (fun n => pitchStep n * linkMinimum n (m n)) atTop (𝓝 0) := by
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/20)
    (by norm_num : (1:ℝ)/20 < 1)
  have a := (t.pow 2).const_mul 152
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at a
  apply squeeze_zero' _ _ a
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact mul_nonneg (by unfold pitchStep PulseSpeed.mesh; positivity) (linkSum n _ hn (r n).2).1.le
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact linkEnvelope n _ hn (r n).1

end LightDeflection.Receiver
