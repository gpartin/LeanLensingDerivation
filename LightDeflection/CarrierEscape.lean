import LightDeflection.CarrierPass
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Carrier
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- A spatial majorant of cumulative signed work suffices, uniformly in the
time cutoff. This allows large local exchanges and cancellation in time. -/
theorem remoteWork {r : Run} {s : ℝ} {B : CubicSite → ℝ} (sum : Summable B)
    (bound : ∀ N i, |work r s N i| ≤ B i) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ t : ℤ in atTop, ∀ N, |supplied r s N t| < ε := by
  obtain ⟨D,hD⟩ := summable_iff_vanishing.mp sum (Set.Iio ε) (gt_mem_nhds pos)
  have far : ∀ᶠ t : ℤ in atTop, ∀ i ∈ D, depth i < t :=
    (eventually_all_finset D).mpr fun i _ => eventually_gt_atTop (depth i)
  filter_upwards [far] with t ht
  intro N
  let U := downstream (reach r.A (N+1)) t
  have sep : Disjoint U D := Finset.disjoint_left.mpr fun i hi h =>
    (not_lt_of_ge (Finset.mem_filter.mp hi).2) (ht i h)
  exact lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs _ U).trans
    (Finset.sum_le_sum fun i _ => bound N i)) (hD U sep)

theorem escapeEstimate {a : Launch} {e s : ℝ} {j : CubicSite} {B : CubicSite → ℝ}
    (sum : Summable B) (bound : ∀ N i, |work (pair a e j) s N i| ≤ B i)
    {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ t : ℤ in atTop, ∀ N,
      |volume (pair a e j) s N t - net (pair a e j) s N t mass| < ε ∧
      -ε < net (pair a e j) s N t mass := by
  filter_upwards [remoteWork sum bound pos,eventually_gt_atTop (depth j + 2)] with t h far
  intro N
  have id := pairBalance s a e j N t far
  have nonneg : 0 ≤ volume (pair a e j) s N t := Finset.sum_nonneg (fun i _ => positive _ _ _)
  constructor
  · rw [id,add_sub_cancel_left]
    exact h N
  · linarith only [id, nonneg, (abs_lt.mp (h N)).2]

/-- At 50 the measured energy deficit in the downstream volume constrains
net exchange, without interpreting a negative exchange as absorption. -/
theorem farLoss {a : Launch} {e : ℝ} {j : CubicSite} (hj : depth j = -2)
    (f : 1.731262 < net (pair a e j) 0 50 4 mass)
    (g : net (pair a e j) 0 50 4 mass < 1.731263)
    (p : 0.947306 < volume (pair a e j) 0 50 4)
    (q : volume (pair a e j) 0 50 4 < 0.947307) :
    0.45 * net (pair a e j) 0 50 4 mass < -supplied (pair a e j) 0 50 4 ∧
    -supplied (pair a e j) 0 50 4 < 0.46 * net (pair a e j) 0 50 4 mass := by
  have id := pairBalance 0 a e j 50 4 (by omega)
  constructor <;> linarith only [id,f,g,p,q]

end LightDeflection.Dynamic.Flyby.Carrier
