import LightDeflection.AreaRemoval
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def axialMass (r p : ℂ) := Complex.normSq r + Complex.normSq p
def along (r p c d : ℂ) := star r*c + star p*d
def crossPart (r p c d : ℂ) := p*c - r*d

theorem channelSquares (r p c d : ℂ) :
    Complex.normSq (along r p c d) + Complex.normSq (crossPart r p c d) =
      axialMass r p * (Complex.normSq c + Complex.normSq d) := by
  simp [along,crossPart,axialMass,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

def basePower (r p a b : ℂ) : ℝ :=
  if axialMass r p = 0 then Complex.normSq a + Complex.normSq b
  else Complex.normSq (along r p a b) / axialMass r p

def sidePower (r p a b t : ℂ) : ℝ :=
  Complex.normSq (crossPart r p a b + (axialMass r p : ℂ)*t) / axialMass r p

theorem massZero {r p : ℂ} (h : axialMass r p = 0) : r = 0 ∧ p = 0 := by
  unfold axialMass at h
  have a := Complex.normSq_nonneg r
  have b := Complex.normSq_nonneg p
  constructor <;> apply Complex.normSq_eq_zero.mp <;> linarith

theorem splitSquares (r p a b t : ℂ) :
    Complex.normSq (a+star p*t) + Complex.normSq (b-star r*t) =
    basePower r p a b + sidePower r p a b t := by
  by_cases h : axialMass r p = 0
  · obtain ⟨rfl,rfl⟩ := massZero h
    simp [basePower,sidePower,axialMass]
  have f := channelSquares r p (a+star p*t) (b-star r*t)
  have w : crossPart r p (a+star p*t) (b-star r*t) =
      crossPart r p a b + (axialMass r p : ℂ)*t := by
    apply Complex.ext <;> simp [crossPart,axialMass,Complex.normSq_apply,Complex.mul_re,Complex.mul_im] <;> ring
  rw [w,show along r p (a+star p*t) (b-star r*t) = along r p a b by unfold along; ring] at f
  rw [basePower,ite_eq_right h,sidePower,← add_div,f,mul_div_cancel_left₀ _ h]

theorem sidePositive (r p a b t : ℂ) : 0 ≤ sidePower r p a b t :=
  div_nonneg (Complex.normSq_nonneg _) (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))

end LightDeflection.Receiver
