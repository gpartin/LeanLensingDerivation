import LightDeflection.Optimize
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Minimal squared change allowed by the norm bound for erasing a
positive margin m. This is necessary, not sufficient, for reversal. -/
def floorCost (m R : ℝ) := (Real.sqrt (R+m) - Real.sqrt R)^2

theorem lossFloor {E R m : ℝ} (e : 0 ≤ E) (r : 0 ≤ R) (p : 0 < m) :
    loss E R < m ↔ E < floorCost m R := by
  have h : loss E R + R = (Real.sqrt E + Real.sqrt R)^2 := by
    rw [loss,Real.sqrt_mul e]
    nlinarith only [Real.sq_sqrt e,Real.sq_sqrt r]
  have k : 0 < Real.sqrt (R+m) - Real.sqrt R :=
    sub_pos.mpr (Real.sqrt_lt_sqrt r (by linarith))
  have a : loss E R < m ↔ Real.sqrt E + Real.sqrt R < Real.sqrt (R+m) := by
    rw [Real.lt_sqrt (by positivity),← h]
    exact ⟨fun x => by linarith,fun x => by linarith⟩
  rw [a,← lt_sub_iff_add_lt,floorCost,Real.sqrt_lt e k.le]

theorem weakLoss {C R : ℝ} :
    Tendsto (fun s : ℝ => loss (C*s^2) R / s) (𝓝[>] 0)
      (𝓝 (2 * Real.sqrt (C*R))) := by
  have h : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have t := (h.const_mul C).add_const (2 * Real.sqrt (C*R))
  rw [mul_zero,zero_add] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have p : 0 < s := hs
  rw [loss,show C*s^2*R = s^2*(C*R) by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq p.le]
  field_simp


end LightDeflection.Dynamic
