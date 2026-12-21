import LightDeflection.KickSample
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def kickMass (p : Shot) (m N : ℕ) :=
  ∑ k ∈ Finset.Ico m N, kickSize p m k ^ 2

theorem kickBudget (p : Shot) {m N : ℕ} (le : m ≤ N) :
    kickMass p m N + 2 * p.tailScore m N ^ 2 ≤ 4 * trailMass p m N := by
  have h := Finset.sum_le_sum (s := Finset.Ico m N) (fun k _ => stepKick p m k)
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at h
  have t : trailMass p m N - (∑ k ∈ Finset.Ico m N, p.tailScore m k ^ 2) =
      p.tailScore m N ^ 2 := by
    rw [trailMass,← Finset.sum_sub_distrib,
      Finset.sum_Ico_eq_sub _ le,Finset.sum_range_sub (fun k => p.tailScore m k ^ 2),
      Finset.sum_range_sub (fun k => p.tailScore m k ^ 2),atSeed]
    ring
  unfold kickMass trailMass
  unfold trailMass at t
  linarith only [h,t]

def active (p : Shot) (m N : ℕ) (b : ℝ) :=
  (Finset.Ico m N).filter (fun k => b ≤ kickSize p m k)

theorem countLower (p : Shot) (m N : ℕ) (b : ℝ) (hb : 0 < b) :
    ((active p m N b).card:ℝ)*b^2 ≤ kickMass p m N := by
  have e := Finset.sum_le_sum (s := active p m N b) (fun k hk =>
    pow_le_pow_left₀ hb.le ((Finset.mem_filter.mp hk).2) 2)
  rw [Finset.sum_const,nsmul_eq_mul] at e
  exact e.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
    (fun _ _ _ => sq_nonneg _))

end LightDeflection.Receiver
