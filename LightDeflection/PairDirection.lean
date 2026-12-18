import LightDeflection.PairTransport
import LightDeflection.CarrierHeading
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

abbrev Field := ℕ → CubicSite → ℂ

def accumulated (f : Field) (N : ℕ) : Bond := fun i d =>
  ∑ n ∈ Finset.range N, c19Weight d * Carrier.flux
    (f n i) (f (n+1) i) (f (n+2) i)
    (f n (nb i d)) (f (n+1) (nb i d)) (f (n+2) (nb i d))

theorem nativeReadout (r : Run) (s : ℝ) (N : ℕ) :
    accumulated (Carrier.amp (lit r s)) N = Carrier.across r s N := rfl

def reflectedField (b : ℤ) (f : Field) : Field := fun n i => f n (mirror b i)
def moment (D : Patch) (b : ℤ) (N : ℕ) (t : ℤ) (f : Field) :=
  plane D t (offset b) (accumulated f N)

variable {D : Patch} {b : ℤ} (sym : reflected b D = D) (N : ℕ) (t : ℤ)

include sym in
theorem flipMoment (f : Field) :
    moment D b N t (reflectedField b f) = -moment D b N t f := by
  unfold moment
  conv_rhs => arg 1; arg 1; rw [← sym]
  rw [plane,plane,reflected,Finset.sum_image (Function.Involutive.injective (twice b)).injOn,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_neg_distrib]
  apply Fintype.sum_equiv flipDir
  intro d
  rw [← mirroredNeighbor,sameDepth,sameDepth,offset,offset,← mirroredNeighbor,armFlip,armFlip]
  simp only [accumulated, reflectedField, keepWeight, ← mirroredNeighbor]
  split <;> ring

theorem negMoment (D : Patch) (b : ℤ) (f : Field) :
    moment D b N t (-f) = moment D b N t f := by
  unfold moment
  congr 1
  funext i d
  apply Finset.sum_congr rfl
  intro n _
  apply congrArg (fun x => c19Weight d * x)
  simp [Carrier.flux, dotR, sub_eq_add_neg, Complex.mul_re]
  ring

include sym in
theorem parityZero {f : Field} (h : reflectedField b f = f ∨ reflectedField b f = -f) :
    moment D b N t f = 0 := by
  have e := flipMoment sym N t f
  rcases h with h|h
  · rw [h] at e
    linarith
  · rw [h,negMoment] at e
    linarith

/-- Arbitrary two time records, including driven ones, with the same diagonal
spatial profile. This is a reconstruction at one spatial frequency. -/
def axial (u v : ℕ → ℂ) : Field := fun n i => profile (Real.pi/3) i * (u n + v n)

include sym in
theorem commonProfile (u v : ℕ → ℂ) :
    moment D b N t (axial u v) = 0 := by
  apply parityZero sym
  left
  funext n i
  have e := planeRatio i (mirror b i)
  rw [sameDepth,sub_self] at e
  have h : circle 0 = 1 := by apply Complex.ext <;> simp [circle]
  simp only [Int.cast_zero,neg_zero,zero_mul,h,one_mul] at e
  exact congrArg (fun z => z * (u n + v n)) e

def evenPart (b : ℤ) (f : Field) : Field := fun n i => (f n i + f n (mirror b i))/2
def oddPart (b : ℤ) (f : Field) : Field := fun n i => (f n i - f n (mirror b i))/2

def mixed (D : Patch) (b : ℤ) (N : ℕ) (t : ℤ) (f g : Field) :=
  moment D b N t (f+g) - moment D b N t f - moment D b N t g

include sym in
theorem lateralResponse (f : Field) :
    moment D b N t f = mixed D b N t (evenPart b f) (oddPart b f) := by
  have e : reflectedField b (evenPart b f) = evenPart b f := by
    funext n i
    simp [reflectedField,evenPart,twice,add_comm]
  have o : reflectedField b (oddPart b f) = -oddPart b f := by
    funext n i
    simp [reflectedField,oddPart,twice]
    ring
  have a : evenPart b f + oddPart b f = f := by
    funext n i
    simp [evenPart,oddPart]
    ring
  rw [mixed,parityZero sym N t (Or.inl e),parityZero sym N t (Or.inr o),a,sub_zero,sub_zero]


theorem fixedWeight (b : ℤ) (i : CubicSite) : weight (mirror b i) = weight i := by
  have h : LeanDirac.latticePhase (Wave.scale (Real.pi/3) ray) (mirror b i) =
      LeanDirac.latticePhase (Wave.scale (Real.pi/3) ray) i := by
    simp [LeanDirac.latticePhase,Wave.scale,ray,LightDeflection.Dynamic.direction,mirror,
      Fin.sum_univ_three]
    ring
  rw [weight,weight,h]

include sym in
/-- The global trace is invariant under the reflection reversing the first moment. -/
theorem traceInvariant (f : Field) (n : ℕ) :
    (∑ i ∈ D, weight i * reflectedField b f n i) = ∑ i ∈ D, weight i * f n i := by
  conv_rhs => arg 1; rw [← sym]
  rw [reflected,Finset.sum_image (Function.Involutive.injective (twice b)).injOn]
  simp only [fixedWeight,reflectedField]

end LightDeflection.Dynamic.Flyby.Modes
