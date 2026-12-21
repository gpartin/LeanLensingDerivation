import LightDeflection.ImpulseSign
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

open Carrier

/-- Difference of the two directed link squares at a single pair of layers. -/
def imbalance (u v a b : ℂ) :=
  (Complex.normSq (b-u) - Complex.normSq (a-v))/4

theorem squareCurrent (u v w a b c : ℂ) :
    flux u v w a b c = imbalance u v a b + imbalance v w b c := by
  simp [flux,imbalance,dotR,Complex.normSq_apply,Complex.mul_re]
  ring

theorem linkPositive (u v a b : ℂ) : 0 ≤ linkEnergy u v a b := by
  unfold linkEnergy
  exact div_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (by norm_num)

theorem squareBound (u v a b : ℂ) : |imbalance u v a b| ≤ linkEnergy u v a b := by
  rw [abs_le,imbalance,linkEnergy]
  constructor <;> linarith [Complex.normSq_nonneg (b-u), Complex.normSq_nonneg (a-v)]

theorem fluxBound (u v w a b c : ℂ) :
    |flux u v w a b c| ≤ linkEnergy u v a b + linkEnergy v w b c := by
  rw [squareCurrent]
  exact (abs_add_le _ _).trans (add_le_add (squareBound ..) (squareBound ..))

theorem commonShift (u v w a b c z : ℂ) :
    flux (u+z) (v+z) (w+z) (a+z) (b+z) (c+z) = flux u v w a b c ∧
    linkEnergy (u+z) (v+z) (a+z) (b+z) = linkEnergy u v a b := by
  simp [squareCurrent,imbalance,linkEnergy]

theorem staticCost {z : ℂ} (nz : z ≠ 0) :
    0 < currentCost z z z z z z ∧ linkEnergy z z z z = 0 := by
  have h := Complex.normSq_pos.mpr nz
  simp [currentCost,pairCost,linkEnergy]
  linarith

def linkAt (f : Field) (n : ℕ) (i l : CubicSite) :=
  linkEnergy (f n i) (f (n+1) i) (f n l) (f (n+1) l)

/-- Four samples of a local time window. No spectral assumption is made. -/
def mix (L : Window) (p q r s : ℝ) :=
  4 * (Complex.normSq L.p*p + Complex.normSq L.q*q + Complex.normSq L.r*r + Complex.normSq L.s*s)

theorem fourSquare (a b c d : ℂ) :
    Complex.normSq (a+b+c+d) ≤
      4 * (Complex.normSq a + Complex.normSq b + Complex.normSq c + Complex.normSq d) := by
  have two (x y : ℂ) : Complex.normSq (x+y) ≤ 2*(Complex.normSq x + Complex.normSq y) := by
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im]
    nlinarith [sq_nonneg (x.re-y.re),sq_nonneg (x.im-y.im)]
  rw [add_assoc (a+b)]
  linarith only [two (a+b) (c+d),two a b,two c d]

theorem windowDiff (L : Window) (f : Field) (m n : ℕ) (i l : CubicSite) :
    Complex.normSq (L.read f m i - L.read f n l) ≤
      mix L (Complex.normSq (f m i - f n l))
        (Complex.normSq (f (m+1) i - f (n+1) l))
        (Complex.normSq (f (m+2) i - f (n+2) l))
        (Complex.normSq (f (m+3) i - f (n+3) l)) := by
  have e : L.read f m i - L.read f n l =
      L.p*(f m i - f n l) + L.q*(f (m+1) i - f (n+1) l) +
      L.r*(f (m+2) i - f (n+2) l) + L.s*(f (m+3) i - f (n+3) l) := by
    unfold Window.read
    ring
  rw [e]
  exact (fourSquare ..).trans_eq (by simp only [map_mul,mix])

theorem windowLink (L : Window) (f : Field) (n : ℕ) (i l : CubicSite) :
    linkAt (L.read f) n i l ≤ mix L (linkAt f n i l) (linkAt f (n+1) i l)
      (linkAt f (n+2) i l) (linkAt f (n+3) i l) := by
  unfold linkAt linkEnergy mix
  have h := windowDiff L f n (n+1) l i
  have k := windowDiff L f (n+1) n l i
  unfold mix at h k
  linarith only [h,k]

end LightDeflection.Dynamic.Flyby.Modes
