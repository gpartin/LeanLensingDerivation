import LightDeflection.SupplyLaw
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def records (z N : ℕ) := (Finset.range N) ×ˢ (Finset.range (extent N z))
def atRecord (f : ℕ → ℕ → ℕ → ℝ) (n z : ℕ) (u : ℕ × ℕ) := f n u.1 (z+u.2)
def integralOn (f : ℕ → ℕ → ℕ → ℝ) (n z N : ℕ) :=
  ∑ u ∈ records z N, atRecord f n z u

theorem rowForm (f : ℕ → ℕ → ℕ → ℝ) (n z N : ℕ) :
    integralOn f n z N = ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (extent N z), f n k (z+j) := by
  rw [integralOn,records,Finset.sum_product]
  rfl

theorem sumIsWork (n z N : ℕ) : integralOn siteWork n z N = outerWork n z N := by
  rw [rowForm]; rfl

def pairedCap (f g : ℕ → ℕ → ℕ → ℝ) (n z N : ℕ) :=
  Real.sqrt ((∑ u ∈ records z N, (atRecord f n z u)^2) *
    ∑ u ∈ records z N, (atRecord g n z u)^2) / 2

def grossWork (n z N : ℕ) := ∑ u ∈ records z N, |atRecord siteWork n z u|
def suppliedPart (n z N : ℕ) := ∑ u ∈ records z N, max 0 (atRecord siteWork n z u)
def absorbedPart (n z N : ℕ) := ∑ u ∈ records z N, max 0 (-atRecord siteWork n z u)

theorem grossBound (n z N : ℕ) : grossWork n z N ≤ pairedCap strength movement n z N := by
  have h : 0 ≤ grossWork n z N := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [← abs_of_nonneg h]
  exact totalPairBound (records z N) (fun u => |atRecord siteWork n z u|) (atRecord strength n z) (atRecord movement n z)
    fun u _ => by rw [abs_abs]; exact siteWorkBound ..

theorem parts (n z N : ℕ) :
    suppliedPart n z N + absorbedPart n z N = grossWork n z N ∧
    suppliedPart n z N - absorbedPart n z N = outerWork n z N := by
  rw [← sumIsWork,integralOn,suppliedPart,absorbedPart,grossWork,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  constructor <;> apply Finset.sum_congr rfl <;> intro u _ <;>
    rcases le_total 0 (atRecord siteWork n z u) with h|h
  all_goals first
    | rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h)]; simp [abs_of_nonneg h]
    | rw [max_eq_left h,max_eq_right (neg_nonneg.mpr h)]; simp [abs_of_nonpos h]

theorem driftBound (n z N : ℕ) :
    |integralOn stiffnessChange n z N| ≤ pairedCap variationSize transverseSize n z N :=
  totalPairBound (records z N) (atRecord stiffnessChange n z) (atRecord variationSize n z) (atRecord transverseSize n z)
    fun _ _ => changeBound ..

end LightDeflection.Receiver
