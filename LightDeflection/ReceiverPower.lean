import LightDeflection.ThirdDrive
noncomputable section
namespace LightDeflection.Dynamic.Links
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2

/-- Normalized layer-three receiver amplitude, including the complex phase. -/
def shape (j : CubicSite) (d : C19Neighbor) (s : ℝ) :=
  let p := matter2 (endSite j d) s
  yc p (matter2 (lead j) s) + yc p (matter2 (nb j d) s)

def strength (j : CubicSite) (d : C19Neighbor) (s : ℝ) :=
  Complex.normSq (shape j d s)

def base := 2 + (bath+bath)/361

variable {j : CubicSite} {d : C19Neighbor}

theorem shapeReal (j : CubicSite) (d : C19Neighbor) (s : ℝ) :
    (shape j d s).re = through j d s := by
  simp [shape,yc,through,carryCore,overlap,dotR,Complex.mul_re,Complex.mul_im,div_eq_mul_inv]
  ring

theorem shapeStart (j : CubicSite) (d : C19Neighbor) :
    through j d 0 = base ∧ (shape j d 0).im = 0 ∧ strength j d 0 = base^2 := by
  have hr : through j d 0 = base := by rw [through,carryCore,overlapZero,overlapZero,base]
  have hi : (shape j d 0).im = 0 := by
    unfold shape
    rw [sameMatter (lead j) (endSite j d),sameMatter (nb j d) (endSite j d)]
    simp [yc,Complex.mul_re,Complex.mul_im,div_eq_mul_inv]
    ring
  exact ⟨hr,hi,by rw [strength,Complex.normSq_apply,shapeReal,hr,hi]; ring⟩

theorem strengthSlope (hj : 2 ≤ lateral j) (hd : rise d = 1) :
    HasDerivAt (strength j d) (2*base*throughSlope j d) 0 := by
  have m (l) : DifferentiableAt ℝ (matter2 l) 0 := (orbitSmooth 2).2 l 2
  have dif : DifferentiableAt ℝ (fun s => (shape j d s).im) 0 := by
    simp only [shape,yc,div_eq_mul_inv,Complex.add_im,Complex.mul_im,Complex.mul_re,
      Complex.star_def,Complex.conj_re,Complex.conj_im]
    fun_prop
  have val := ((throughDerivative hj hd).pow 2).add (dif.hasDerivAt.pow 2)
  simp only [(shapeStart j d).1,(shapeStart j d).2.1, Nat.cast_ofNat,
    show 2-1=1 by rfl,pow_one,mul_zero,zero_mul,add_zero] at val
  apply HasDerivAt.congr_of_eventuallyEq val
  filter_upwards with s
  simp [strength,Complex.normSq_apply,shapeReal,sq]

private theorem sandwich {x y a b : ℝ} (l : x < y) (u : y < x + 8*(a-b)) :
    0 < y-x ∧ y-x < 8*(a-b) := by constructor <;> linarith

attribute [local irreducible] strength through throughSlope

theorem powerOrder (hj : 2 ≤ lateral j) (hd : d ∈ outerThree) :
    ∀ᶠ s : ℝ in 𝓝[>] 0,
      0 < strength j (flipDir d) s - strength j d s ∧
      strength j (flipDir d) s - strength j d s <
        8 * (through j (flipDir d) s - through j d s) := by
  obtain ⟨r,o⟩ := outerFacts hd
  have t := (flipFacts d).1.trans r
  have g := (sharesBounds (weakShares (j:=j) (d:=d) hj o)).2.1
  have b : 0 < base ∧ 2*base < 8 := by norm_num [base,bath,w,K,Stage2.slope]
  have z : 0 < base^2 := pow_pos b.1 _
  have inc := strengthSlope hj t
  have out := strengthSlope hj r
  have lower := compareRight out inc (shapeStart j d).2.2 (shapeStart j _).2.2 z
    (mul_lt_mul_of_pos_left (sub_pos.mp g) (by exact mul_pos (by norm_num) b.1))
  have upper := compareRight inc (out.add (((throughDerivative hj t).sub
    (throughDerivative hj r)).const_mul 8)) (shapeStart j _).2.2
    (by
      change strength j d 0 + 8 * (through j (flipDir d) 0 - through j d 0) = _
      rw [(shapeStart j d).2.2,(shapeStart j (flipDir d)).1,(shapeStart j d).1]
      ring) z
    (by linarith only [mul_lt_mul_of_pos_right b.2 g])
  filter_upwards [lower,upper] with s l u
  exact sandwich l.2 u.2

end LightDeflection.Dynamic.Links
