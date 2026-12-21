import LightDeflection.LineRecord
import LightDeflection.Reciprocal
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

/-- Normalize by the mesh. The step h multiplies both totals by the
same fixed positive constant. -/
def collectedAt (D n m : ℕ) := pitchStep n * weight (testShot D n) m (D*n) 0
def afterAt (D n m : ℕ) :=
  pitchStep n * ∑ k ∈ Finset.Ico (m+1) (D*n+1), linePower n m k

theorem silentPower (D n m k : ℕ) (h : k < m) :
    powerAt (testShot D n) m 0 k = 0 := by
  have z : (testShot D n).read m k = 0 := unlit D n m environment.self_of_nhds.1 k h
  have e := (powerBounds (testShot D n) m k).2
  rw [z,zero_pow (by decide : 2 ≠ 0)] at e
  exact le_antisymm e (powerPositive _ _ _ _)

theorem splitWeight (D n m : ℕ) (hm : m ≤ 2*n) (le : m ≤ D*n) :
    collectedAt D n m - afterAt D n m =
      pitchStep n * powerAt (testShot D n) m 0 m := by
  have early : (∑ k ∈ Finset.range m, linePower n m k) = 0 := by
    apply Finset.sum_eq_zero
    intro k h
    have u := Finset.mem_range.mp h
    rw [← powerExact hm (u.le.trans le),silentPower _ _ _ _ u]
  rw [collectedAt,afterAt,(stationReduction D n m hm).1,lineWeight,
    Finset.sum_Ico_eq_sub _ (Nat.succ_le_succ le),Finset.sum_range_succ _ m,
    early,zero_add,powerExact hm le]
  ring

theorem prefixGone (D : ℕ) (h : 2 ≤ D) (m : ℕ → ℕ)
    (r : ∀ n, n ≤ m n ∧ m n ≤ 2*n) :
    Tendsto (fun n => collectedAt D n (m n) - afterAt D n (m n)) atTop (𝓝 0) := by
  have u : Tendsto pitchStep atTop (𝓝 0) := PulseSpeed.meshSmall.mono_right nhdsWithin_le_nhds
  apply squeeze_zero' _ _ u
  all_goals
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    obtain ⟨a,b⟩ := r n
    rw [splitWeight D n _ b (b.trans (Nat.mul_le_mul_right n h))]
    have s : 0 ≤ pitchStep n := by unfold pitchStep PulseSpeed.mesh; positivity
  · exact mul_nonneg s (powerPositive _ _ _ _)
  · have f := (Shot.firstBand (testShot D n) (hn.trans_le a)).2
    have t : (testShot D n).scale = 1 := by norm_num [Shot.scale,testShot,exampleLaunch]
    rw [t,mul_one] at f
    have w := f.trans (pow_le_one₀ (by norm_num) (by norm_num))
    have v : 0 ≤ (testShot D n).read (m n) (m n) := by unfold Shot.read size; positivity
    exact mul_le_of_le_one_right s ((powerBounds _ _ _).2.trans (pow_le_one₀ v w))

theorem shortWindowFails :
    Tendsto (fun n => collectedAt 2 n (2*n)) atTop (𝓝 0) := by
  have e := prefixGone 2 le_rfl (fun n => 2*n) (fun n => by omega)
  simpa [afterAt] using e

end LightDeflection.Receiver
