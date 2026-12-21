import LightDeflection.JointLight
import LightDeflection.JointMatter
noncomputable section
namespace LightDeflection.Joint
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000
open LightDeflection.Dynamic.Flyby LightDeflection.Matter

theorem phaseSpring (x : Q) (i : CubicSite) :
    spring x i = -∑ d, c19Weight d * ∑ k, phaseLink (x.chi i k) (x.chi (nb i d) k) := by
  unfold spring torque lap scalarC19Laplacian
  simp only [Finset.mul_sum,Complex.im_sum]
  rw [Finset.sum_comm,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp [phaseLink,nb,Complex.mul_im,Complex.mul_re]
  ring

theorem temporalPhase (x y : Q) (i : CubicSite) :
    regulatorQ x y i = (∑ k, phaseLink (x.chi i k) (y.chi i k)) / (1/19) := rfl

theorem phaseOnly (x y : ℕ → ℂ) (ω : ℝ) (N : ℕ)
    (hx : ∀ n < N, x (n+2) - x n = (ω:ℂ)*Complex.I*x (n+1))
    (hy : ∀ n < N, y (n+2) - y n = (ω:ℂ)*Complex.I*y (n+1))
    (hb : sideBand x y N = sideBand x y 0) :
    integrated ω x y N = ω * ∑ n ∈ Finset.range N, phaseLink (x (n+1)) (y (n+1)) := by
  have z (n) (hn : n ∈ Finset.range N) :
      crossTerm ω (x n) (x (n+1)) (x (n+2)) (y n) (y (n+1)) (y (n+2)) = 0 := by
    simp [crossTerm,mismatch,hx n (Finset.mem_range.mp hn),hy n (Finset.mem_range.mp hn),dotR]
  rw [integrated,Finset.sum_eq_zero z,hb,sub_self,add_zero,add_zero]

end LightDeflection.Joint
