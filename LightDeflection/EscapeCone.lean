import LightDeflection.OutgoingControl
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (j : CubicSite) (s : ℝ) (t : ℤ)

def frontEnergy (n : ℕ) := Carrier.volume (setup j) s n t

def rearEnergy (n : ℕ) :=
  ∑ i ∈ (cloud j n).filter (fun i => depth i < t), Carrier.energy (lit (setup j) s) n i

theorem capRear (n : ℕ) :
    rearMoment j s t (ahead j) n ≤ ((t:ℝ) - depth j) * rearEnergy j s t n := by
  rw [rearEnergy,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_right _ (Carrier.positive _ _ _)
  have h : depth i < t := (Finset.mem_filter.mp hi).2
  exact sub_le_sub (by exact_mod_cast h.le) le_rfl

theorem capFront (n : ℕ) :
    frontMoment j s t (ahead j) n ≤ 2 * ((n:ℝ)+1) * frontEnergy j s t n := by
  rw [frontEnergy,Carrier.volume,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_right _ (Carrier.positive _ _ _)
  have w := narrow j (N:=n+1) (Finset.mem_filter.mp hi).1
  have h := abs_nonneg (lateral i - lateral j)
  unfold ahead
  exact_mod_cast (show depth i - depth j ≤ 2*((n:ℤ)+1) by omega)

theorem capInward (n : ℕ) :
    |frontMoment j s t (inwardAxis j) n| + frontMoment j s t (ahead j) n ≤
      2 * ((n:ℝ)+1) * frontEnergy j s t n := by
  rw [frontEnergy,Carrier.volume,Finset.mul_sum,frontMoment,frontMoment]
  refine le_trans (add_le_add_left (Finset.abs_sum_le_sum_abs _ _) _) ?_
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have h := Carrier.positive (lit (setup j) s) n i
  rw [abs_mul,abs_of_nonneg h,← add_mul]
  apply mul_le_mul_of_nonneg_right _ h
  have w := narrow j (N:=n+1) (Finset.mem_filter.mp hi).1
  rw [inwardAxis,abs_neg,arm,ahead]
  exact_mod_cast (show |lateral i - lateral j| + (depth i - depth j) ≤ 2*((n:ℤ)+1) by omega)

/-- A lower bound on the whole forward moment forces energy across
a moving cut. No bound on backward travel distance is needed. -/
theorem escapeFloor (n : ℕ) :
    firstMoment j s (ahead j) 0 + integratedWork j s (ahead j) n +
      transportSum j s alongAxis n - ((t:ℝ) - depth j) * rearEnergy j s t n ≤
      2 * ((n:ℝ)+1) * frontEnergy j s t n := by
  rw [← fullMotion j s _ _ (measureAhead j),splitCloud j s t]
  linarith only [capRear j s t n,capFront j s t n]

theorem frontDepth (n : ℕ) :
    ((t:ℝ) - depth j) * frontEnergy j s t n ≤ frontMoment j s t (ahead j) n := by
  rw [frontEnergy,Carrier.volume,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_right _ (Carrier.positive _ _ _)
  have h : t ≤ depth i := (Finset.mem_filter.mp hi).2
  exact sub_le_sub (by exact_mod_cast h) le_rfl

end LightDeflection.Dynamic.Flyby.Modes
