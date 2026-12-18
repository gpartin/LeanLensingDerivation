import LightDeflection.WeakResponse
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

def waveCost (f : Field) (n : ℕ) (i : CubicSite) :=
  337/2 * Complex.normSq (f (n+1) i - f n i) +
    ∑ d : C19Neighbor, c19Weight d *
      Carrier.linkEnergy (f n i) (f (n+1) i) (f n (nb i d)) (f (n+1) (nb i d))

def overlapCost (f g : Field) (n : ℕ) (i : CubicSite) :=
  337/2 * dotR (f (n+1) i - f n i) (g (n+1) i - g n i) +
    ∑ d : C19Neighbor, c19Weight d *
      ((dotR (f n (nb i d) - f (n+1) i) (g n (nb i d) - g (n+1) i) +
        dotR (f (n+1) (nb i d) - f n i) (g (n+1) (nb i d) - g n i))/4)

theorem wavePositive (f : Field) (n : ℕ) (i : CubicSite) : 0 ≤ waveCost f n i :=
  add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))
    (Finset.sum_nonneg fun d _ => mul_nonneg (wPos d).le (linkPositive ..))

theorem costFlip (f : Field) (n : ℕ) (b : ℤ) (i : CubicSite) :
    waveCost (reflectedField b f) n i = waveCost f n (mirror b i) := by
  simp only [waveCost,reflectedField]
  congr 1
  apply Fintype.sum_equiv flipDir
  intro d
  rw [mirroredNeighbor,keepWeight]

def blend (f g : Field) (a : ℝ) : Field := fun k i => f k i + (a:ℂ) * g k i

theorem costSquare (f g : Field) (n : ℕ) (i : CubicSite) (a : ℝ) :
    waveCost (blend f g a) n i =
      waveCost f n i + (2*a)*overlapCost f g n i + a^2*waveCost g n i := by
  have form (x y u v : ℂ) :
      Complex.normSq (x+(a:ℂ)*u-(y+(a:ℂ)*v)) =
      Complex.normSq (x-y)+2*a*dotR (x-y) (u-v)+a^2*Complex.normSq (u-v) := by
    simp [dotR,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
    ring
  have collect (u v w x y z : ℝ) : (u+v)+2*a*(w+x)+a^2*(y+z) =
      (u+2*a*w+a^2*y)+(v+2*a*x+a^2*z) := by ring
  rw [waveCost,waveCost,overlapCost,waveCost,collect]
  simp only [blend,Carrier.linkEnergy,form,Finset.mul_sum]
  congr 1
  · ring
  · simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    ring

theorem parityPair (f : Field) (b : ℤ) (n : ℕ) (i : CubicSite) :
    let e := evenPart b f
    let o := oddPart b f
    waveCost f n i - waveCost f n (mirror b i) = 4*overlapCost e o n i ∧
    waveCost f n i + waveCost f n (mirror b i) = 2*(waveCost e n i + waveCost o n i) := by
  intro e o
  have a : blend e o 1 = f := by
    funext k x
    simp [blend,e,o,evenPart,oddPart]; ring
  have d : blend e o (-1) = reflectedField b f := by
    funext k x
    simp [blend,e,o,evenPart,oddPart,reflectedField]; ring
  have p := costSquare e o n i 1
  have q := costSquare e o n i (-1)
  rw [a] at p
  rw [d,costFlip] at q
  constructor <;> linarith only [p,q]

theorem overlapBound (f g : Field) (n : ℕ) (i : CubicSite) (a : ℝ) :
    a * |2*overlapCost f g n i| ≤ waveCost f n i + a^2 * waveCost g n i := by
  have p := wavePositive (blend f g a) n i
  have q := wavePositive (blend f g (-a)) n i
  rw [costSquare] at p q
  rcases le_total 0 (2 * overlapCost f g n i) with h|h
  · rw [abs_of_nonneg h]; linarith only [q]
  · rw [abs_of_nonpos h]; linarith only [p]

end LightDeflection.Dynamic.Flyby.Modes
