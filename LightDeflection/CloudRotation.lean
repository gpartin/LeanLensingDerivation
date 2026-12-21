import LightDeflection.CloudTurn
import LightDeflection.BodyCalibration
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

/-- Hermitian determinant identity in the native wedge coordinates. -/
theorem turnGram (c p r : C3) :
    pairC (wedge c p) (wedge p r) =
      pairC c p * pairC p r - pairC c r * pairC p p := by
  simp [pairC,wedge,Fin.sum_univ_succ]
  ring

def pairing (x : Q) (i : CubicSite) := pairC (x.chi i) (x.psi i)

def rotation (q : ℕ → Q) (n : ℕ) (i : CubicSite) :=
  wedge ((q (n+1)).psi i) (residualP q n i)

variable {q b : ℕ → Q} {A : Patch}

theorem turnProduct (h : Stage1.FreelyEvolves (1/19) q) (n : ℕ) (i : CubicSite) :
    let y := q (n+1)
    pairC (W y i) (rotation q n i) =
      pairing y i * pairC (y.psi i) (residualP q n i) := by
  dsimp only [rotation,W,pairing]
  rw [turnGram,(residualPair h n i).1,zero_mul,sub_zero]

theorem turnCharge (c : Dressed q b A) (n : ℕ) (i : CubicSite) :
    excess q b (n+1) i - excess q b n i =
      (1/19)*(pairC ((q (n+1)).psi i) (residualP q n i)).im := by
  rw [excessStep c,(residualPair c.body n i).2]
  have z (a b : C3) : (pairC a b).im = torque a b := by simp [pairC,torque,Complex.im_sum]
  rw [Complex.mul_im,z,lapTorque]
  norm_num
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  ring

/-- This expression is used only on a nonorthogonal site. -/
def turning (q : ℕ → Q) (n : ℕ) (i : CubicSite) :=
  (pairC (W (q (n+1)) i) (rotation q n i) / pairing (q (n+1)) i).im

theorem transferByTurn (c : Dressed q b A) (n : ℕ) (i : CubicSite)
    (mix : pairing (q (n+1)) i ≠ 0) :
    excess q b (n+1) i - excess q b n i = (1/19)*turning q n i := by
  rw [turnCharge c,turning,turnProduct c.body,mul_div_cancel_left₀ _ mix]

theorem fixedWhenScalar (c : Dressed q b A) (n : ℕ) (i : CubicSite)
    (mix : pairing (q (n+1)) i ≠ 0) (row : scalarRow q n i) :
    excess q b (n+1) i = excess q b n i := by
  apply sub_eq_zero.mp
  rw [turnCharge c,scalarZero c.body row mix]
  simp [pairC]

theorem tiltNeeded (c : Dressed q b A) (n : ℕ) (i : CubicSite)
    (mix : pairing (q (n+1)) i ≠ 0) (move : excess q b (n+1) i ≠ excess q b n i) :
    rotation q n i ≠ 0 := by
  intro z
  have t := transferByTurn c n i mix
  apply move
  apply sub_eq_zero.mp
  simpa [turning,z,pairC] using t

end LightDeflection.Matter
