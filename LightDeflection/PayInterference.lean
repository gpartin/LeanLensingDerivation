import LightDeflection.PayReading
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def springSquare (n m N : ℕ) :=
  ∑ k ∈ Finset.Ico (m+1) (N+1), Complex.normSq (fromSpring n (2*m) k)
def correctionSquare (n m N : ℕ) :=
  ∑ k ∈ Finset.Ico (m+1) (N+1), Complex.normSq (fromReturn n (2*m) k)
def overlapScore (n m N : ℕ) :=
  ∑ k ∈ Finset.Ico (m+1) (N+1), dotR (fromSpring n (2*m) k) (fromReturn n (2*m) k)
def matterSquare (n m N : ℕ) :=
  ∑ k ∈ Finset.Ico (m+1) (N+1), Complex.normSq (transP n (k+1) (2*m))

theorem pulseInterference (n m N : ℕ) (hn : 0 < n) (hm : 0 < m) :
    springSquare n m N + correctionSquare n m N + 2 * overlapScore n m N +
      radius0^2 * matterSquare n m N =
    radius0^2 * ∑ k ∈ Finset.Ico (m+1) (N+1), linePower n m k := by
  have e (a b : ℂ) : Complex.normSq (a+b) = Complex.normSq a + Complex.normSq b +
      2 * dotR a b := by
    simp [Complex.normSq_apply,dotR,Complex.mul_re]
    ring
  simp only [springSquare,correctionSquare,overlapScore,matterSquare,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [← e]
  exact readPower n m k hn hm

theorem narrowOverlap (n m N : ℕ) :
    overlapScore n m N ^ 2 ≤ springSquare n m N * correctionSquare n m N := by
  apply costQuadratic (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
  intro t
  simp only [correctionSquare,overlapScore,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro k _
  suffices h : ∀ a b : ℂ, 2*t*dotR a b - t^2*Complex.normSq a ≤ Complex.normSq b from h _ _
  intro a b
  have e := Complex.normSq_nonneg (b - (t:ℂ)*a)
  simp [Complex.normSq_apply,Complex.mul_re,dotR] at e ⊢
  linarith only [e]

theorem necessaryCancellation (n m N : ℕ) (hn : 0 < n) (hm : 0 < m) :
    (Real.sqrt (springSquare n m N) - Real.sqrt (correctionSquare n m N))^2 +
      radius0^2 * matterSquare n m N ≤
    radius0^2 * ∑ k ∈ Finset.Ico (m+1) (N+1), linePower n m k := by
  have a : 0 ≤ springSquare n m N := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have b : 0 ≤ correctionSquare n m N := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have e := Real.sqrt_le_sqrt (narrowOverlap n m N)
  rw [Real.sqrt_sq_eq_abs,Real.sqrt_mul a] at e
  rw [← pulseInterference n m N hn hm,sub_sq,Real.sq_sqrt a,Real.sq_sqrt b]
  linarith only [(neg_le_abs _).trans e]

end LightDeflection.Receiver
