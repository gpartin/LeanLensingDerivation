import LightDeflection.LinkBarrier
import LightDeflection.MirrorKicks

noncomputable section
namespace LightDeflection.Dynamic.Links
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Centered displacement from the two available layers. -/
def moveAt (c : Screen.Channel) (a x : Q) (i : CubicSite) :=
  2 * (Screen.value c x i 0 - Screen.value c a i 0) +
    (Wave.tick:ℂ)^2 * Screen.push c x i 0

def blend (a x : Q) (i k : CubicSite) :=
  dotR (-adj (x.psi i) (W x k) 0 / 361) (moveAt .chi a x i) +
  dotR (pullP x i k 0) (moveAt .psi a x i)

def areaNow (a x : Q) (i : CubicSite) (d : C19Neighbor) :=
  c19Weight d * (blend a x i (nb i d) - blend a x (nb i d) i) / 2

/-- Only the current layer contributes to the change of the χ half-link. -/
def drive (x : Q) (i : CubicSite) (d : C19Neighbor) :=
  c19Weight d * (dotR (x.chi (nb i d) 0) (Screen.push .chi x i 0) -
    dotR (x.chi i 0) (Screen.push .chi x (nb i d) 0)) / 722

variable {q : History} (h : Stage1.FreelyEvolves Wave.tick q)
include h

theorem centeredMove (n : ℕ) (i : CubicSite) :
    dc q n i 0 = moveAt .chi (q n) (q (n+1)) i ∧
    dp q n i 0 = moveAt .psi (q n) (q (n+1)) i := by
  rw [dc,dp,forced h n]
  simp only [advance,advanceRow,moveAt,Screen.value,Screen.push]
  constructor <;> ring

theorem areaLaw (n : ℕ) : mixedLink q n = areaNow (q n) (q (n+1)) := by
  funext i d
  simp only [mixedLink,mixedFeed,areaNow,blend,(centeredMove h n _).1,(centeredMove h n _).2]

omit h in
private theorem wedgeStep (w : ℝ) (a b x y f g : ℂ) :
    w * (dotR y (2*x-a+(Wave.tick:ℂ)^2*f) - dotR x (2*y-b+(Wave.tick:ℂ)^2*g))/2 =
    w * (dotR b x - dotR a y)/2 + w * (dotR y f - dotR x g)/722 := by
  rw [show Wave.tick = 1/19 by rfl]
  simp [dotR,Complex.mul_re,Complex.mul_im,div_eq_mul_inv,sq]
  ring

theorem advanceHalf (n : ℕ) (i : CubicSite) (d : C19Neighbor) :
    halfLink q (n+1) i d = halfLink q n i d + drive (q (n+1)) i d := by
  rw [halfLink,show n+1+1 = n+2 by rfl,forced h n]
  exact wedgeStep (c19Weight d) ((q n).chi i 0) ((q n).chi (nb i d) 0)
    ((q (n+1)).chi i 0) ((q (n+1)).chi (nb i d) 0)
    (Screen.push .chi (q (n+1)) i 0) (Screen.push .chi (q (n+1)) (nb i d) 0)

theorem updateLink (n : ℕ) (i : CubicSite) (d : C19Neighbor) :
    current q n 0 i d = 2 * halfLink q n i d + drive (q (n+1)) i d +
      areaNow (q n) (q (n+1)) i d := by
  rw [splitLink,advanceHalf h,areaLaw h]
  ring

theorem thirdPair (j : CubicSite) (p : Index) :
    rest q j p 0 = duo j p.1 p.2 (halfLink q 2) +
      duo j p.1 p.2 (drive (q 3)) + duo j p.1 p.2 (areaNow (q 2) (q 3)) := by
  rw [firstRest,areaLaw h]
  unfold duo
  rw [show (3:ℕ) = 2+1 by rfl,advanceHalf h 2,advanceHalf h 2]
  ring

end LightDeflection.Dynamic.Links
