import LightDeflection.CloudTest
import LightDeflection.BodyExtension
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

/-- Phase charge of the regulator on the same two time layers. -/
def regulatorQ (x y : Q) (i : CubicSite) :=
  torque (x.chi i) (y.chi i) / (1/19)

def cloudExcess (q r : ℕ → Q) (n : ℕ) (i : CubicSite) :=
  regulatorQ (q n) (q (n+1)) i - regulatorQ (r n) (r (n+1)) i

def spring (y : Q) (i : CubicSite) := torque (y.chi i) (lap y.chi i)

theorem springTorque (p c z l : C3) :
    torque c (kickC p c z l) = torque p (kickP p c z) - 2*torque c l := by
  have cross : torque c (adj p z) = -torque p (adj c z) := by
    rw [torqueAdj,torqueAdj]
    simp [torque,wedge,Fin.sum_univ_succ,Complex.mul_re,Complex.mul_im]
    ring
  have a : torque c (kickC p c z l) = 2/361 * torque c (adj p z) - 2*torque c l := by
    unfold torque
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    unfold kickC
    generalize (-(density p+3*(density c-361)^5/19^8)) = d
    simp [c3Add,c3ScaleReal,Complex.mul_re,Complex.mul_im]
    ring
  rw [a,cross,rowTorque,torqueAdj]
  ring

theorem springBalance (x y : Q) (i : CubicSite) :
    regulatorQ y (advance (1/19) x y) i - regulatorQ x y i =
      charge y (advance (1/19) x y) i - charge x y i - (2/19)*spring y i := by
  have a : regulatorQ y (advance (1/19) x y) i - regulatorQ x y i =
      (1/19)*torque (y.chi i) (kickC (y.psi i) (y.chi i) (lap (W y) i) (lap y.chi i)) := by
    unfold regulatorQ torque
    rw [← sub_div,← Finset.sum_sub_distrib,Finset.sum_div,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp [advance,advanceRow,Complex.mul_im,Complex.mul_re,pow_two]
    ring
  rw [a,timeTorque,springTorque,spring]
  ring

variable {q r : ℕ → Q} {A : Patch}

theorem separationStep (b : Dressed q r A) (n : ℕ) (i : CubicSite) :
    cloudExcess q r (n+1) i - excess q r (n+1) i =
      cloudExcess q r n i - excess q r n i -
      (2/19)*(spring (q (n+1)) i - spring (r (n+1)) i) := by
  unfold cloudExcess excess
  rw [forced b.body n,forced b.background n]
  linarith only [springBalance (q n) (q (n+1)) i,springBalance (r n) (r (n+1)) i]

theorem separation (b : Dressed q r A) (i : CubicSite)
    (eq : cloudExcess q r 0 i = excess q r 0 i) (N : ℕ) :
    cloudExcess q r N i - excess q r N i =
      -(2/19)*∑ n ∈ Finset.range N, (spring (q (n+1)) i - spring (r (n+1)) i) := by
  induction N with
  | zero => simp [eq]
  | succ n ih =>
    rw [separationStep b,ih,Finset.sum_range_succ]
    ring

theorem smoothSpring (y : Q) (a : ℂ) (f g : Shape)
    (hy : ∀ i, y.chi i = ![(f i:ℂ),0,a * (g i:ℂ)]) (i : CubicSite) : spring y i = 0 := by
  unfold spring torque lap scalarC19Laplacian
  simp only [Finset.mul_sum,Complex.im_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro d _
  simp [hy,Fin.sum_univ_succ,Complex.mul_re,Complex.mul_im]
  ring

end LightDeflection.Matter
