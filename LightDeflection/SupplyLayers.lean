import LightDeflection.SupplyStart
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def stationDrift (n m N : ℕ) :=
  ∑ k ∈ Finset.Ico (m+2) N, stiffnessChange n k (2*m)

def stationCost (n m N : ℕ) :=
  ∑ k ∈ Finset.Ico (m+2) N, (variationSize n k (2*m))^2

theorem peelRow (n z N : ℕ) (hz : z ≤ 2*N+2) :
    integralOn stiffnessChange n z N =
      (∑ k ∈ Finset.range N, stiffnessChange n k z) +
      integralOn stiffnessChange n (z+1) N := by
  rw [rowForm,rowForm,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [show extent N z = extent N (z+1)+1 by unfold extent; omega,
    Finset.sum_range_succ',add_comm,Nat.add_zero]
  apply congrArg (stiffnessChange n k z + ·)
  apply Finset.sum_congr rfl
  intro j _
  rw [show z+(j+1) = z+1+j by omega]

theorem stationSplit (n m N : ℕ) (hn : 0 < n) (hm : 0 < m) (h : m+2 ≤ N) :
    integralOn stiffnessChange n (2*m) N =
    stationDrift n m N + stiffnessChange n (m+1) (2*m) +
      integralOn stiffnessChange n (2*m+1) N := by
  have a : (∑ k ∈ Finset.range (m+1), stiffnessChange n k (2*m)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    exact (delayChange n m k _ hn hm (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) le_rfl).1
  rw [peelRow n (2*m) N (by omega),stationDrift,Finset.sum_Ico_eq_sub _ h,
    Finset.sum_range_succ _ (m+1),a,zero_add,sub_add_cancel]

theorem stationSquare (n m N : ℕ) :
    4*stationDrift n m N ^ 2 ≤ stationCost n m N *
      ∑ j ∈ Finset.Ico (m+1) (N+1), linePower n m j := by
  let s := Finset.Ico (m+2) N
  let f (k : ℕ) := variationSize n k (2*m)
  let g (k : ℕ) := transverseSize n k (2*m)
  have a := totalPairBound s (fun k => stiffnessChange n k (2*m)) f g
    (fun k _ => changeBound n k (2*m))
  have c : 0 ≤ (∑ k ∈ s, f k ^ 2) * ∑ k ∈ s, g k ^ 2 := by positivity
  have b := pow_le_pow_left₀ (abs_nonneg _) a 2
  rw [sq_abs,div_pow,Real.sq_sqrt c] at b
  have e : 4*stationDrift n m N ^ 2 ≤ stationCost n m N * ∑ k ∈ s, g k ^ 2 := by
    unfold stationDrift stationCost
    unfold s f at b
    linarith only [b]
  apply e.trans
  apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have t (j : ℕ) : g (j+1)^2 = linePower n m j := by
    simp only [g,transverseSize,pairLengthSq,transC,transP,valueAt,linePower,
      signalPower,Complex.normSq_eq_norm_sq,Nat.cast_mul,Nat.cast_ofNat]
  have w : (∑ k ∈ s, g k ^ 2) ≤ ∑ k ∈ Finset.Ico (m+2) (N+2), g k ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => Finset.mem_Ico.mpr
      ⟨(Finset.mem_Ico.mp hk).1,by have := (Finset.mem_Ico.mp hk).2; omega⟩)
      (fun _ _ _ => sq_nonneg _)
  apply w.trans
  rw [← Finset.sum_Ico_add' (fun k => g k ^ 2) (m+1) (N+1) 1]
  exact le_of_eq (Finset.sum_congr rfl fun k _ => t k)

end LightDeflection.Receiver
