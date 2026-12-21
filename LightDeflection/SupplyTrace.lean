import LightDeflection.SupplyBalance
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def lateTrace (n m N : ℕ) := ∑ k ∈ Finset.Ico (m+1) N, direct n k (2*m)
def lateCost (n m N : ℕ) := ∑ k ∈ Finset.Ico (m+1) N, Complex.normSq (behind n k (2*m))

theorem traceSplit (n m N : ℕ) (hn : 0 < n) (hm : m < N) :
    lateTrace n m N =
      netCut n N (2*m) - other n N (2*m) - direct n m (2*m) := by
  rw [lateTrace,Finset.sum_Ico_eq_sub _ hm,Finset.sum_range_succ,
    directQuiet n m hn,zero_add,directSum]

theorem lateCostNonneg (n m N : ℕ) : 0 ≤ lateCost n m N :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem costQuadratic {c x p : ℝ} (hc : 0 ≤ c) (h : ∀ t : ℝ, 2*t*x-t^2*c ≤ p) :
    x^2 ≤ c*p := by
  rcases hc.eq_or_lt with u|u
  · subst c
    by_cases e : x = 0
    · simp [e]
    have a := h ((p+1)/(2*x))
    rw [mul_zero,sub_zero,show 2*((p+1)/(2*x))*x=p+1 by field_simp] at a
    linarith
  · have a := mul_le_mul_of_nonneg_left (h (x/c)) u.le
    rw [show c*(2*(x/c)*x-(x/c)^2*c)=x^2 by field_simp; ring] at a
    exact a

theorem traceSquare (n m N : ℕ) :
    lateTrace n m N ^ 2 ≤ lateCost n m N *
      ∑ k ∈ Finset.Ico (m+1) (N+1), linePower n m k := by
  apply costQuadratic (lateCostNonneg ..)
  intro t
  have e := Finset.sum_le_sum (s := Finset.Ico (m+1) N) (fun k _ => oneSample n m k t)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum] at e
  apply e.trans
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hk => Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hk).1,
      (Finset.mem_Ico.mp hk).2.trans (Nat.lt_succ_self _)⟩)
    (fun k _ _ => add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))

end LightDeflection.Receiver
