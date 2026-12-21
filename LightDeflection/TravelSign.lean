import LightDeflection.TravelLink
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

theorem startQuiet (n : ℕ) (z : ℤ) (h : 0 < z) :
    contactTerm n 0 z = 0 := by
  have t (k : ℕ) (a : k = 0 ∨ k = 1) : valueAt n k z = 0 := by
    have w : lineRun n k = slabInput n k := by rcases a with rfl|rfl <;> rfl
    rw [valueAt,w]
    simpa only [slabInput,ite_eq_right (not_le.mpr h)] using (gravityAxial 0 k 0).1
  simp only [contactTerm,t 0 (Or.inl rfl),t 1 (Or.inr rfl)]
  simp [dotR]

def travelCost (n k : ℕ) (z : ℤ) (b : ℝ) :=
  Complex.normSq (contrast n (k+1) z - (b:ℂ)*swing n k z)

def travelScale (n k : ℕ) (z : ℤ) (b : ℝ) :=
  Complex.normSq (contrast n (k+1) z) + b^2 * Complex.normSq (swing n k z)

theorem travelSquare (n k : ℕ) (z : ℤ) (b : ℝ) :
    travelScale n k z b - travelCost n k z b = 2*b*aligned n k z := by
  simp [aligned,travelCost,travelScale,dotR,Complex.mul_re,Complex.normSq_apply]
  ring

def forwardTest (n : ℕ) (z : ℤ) (b : ℝ) :=
  (∑ k ∈ Finset.range (76*n), travelCost n k z b) +
    2*b*(contactTerm n (76*n) z + max 0 (-other n (76*n) z)) <
    ∑ k ∈ Finset.range (76*n), travelScale n k z b

theorem directionTest (n : ℕ) (z : ℤ) (hz : 0 < z) (b : ℝ) (hb : 0 < b) :
    forwardTest n z b ↔ passes 76 n z := by
  rw [passesIff,edgeDebit,startQuiet n z hz,sub_zero,forwardTest,
    ← lt_sub_iff_add_lt',← Finset.sum_sub_distrib]
  simp_rw [travelSquare]
  rw [← Finset.mul_sum,mul_lt_mul_iff_right₀ (by positivity : 0 < 2*b)]

end LightDeflection.Receiver
