import LightDeflection.GreenOrder
import LightDeflection.VacuumResponse
import LightDeflection.Passage
import LeanMaxwellDerivation.Radiation
import LeanGravityDerivation.Stage2.PointSource
noncomputable section
namespace LightDeflection.EmptyFar
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000

/-- A different boundary condition from the populated reference. -/
def R (s : ℝ) (i : CubicSite) := 19 - s*c19SliceKernel i
def source (i : CubicSite) : ℝ := if i = 0 then 1 else 0
def P (s : ℝ) (i : CubicSite) :=
  -w (R s i ^ 2) + 12*s*source i / R s i
def field (s : ℝ) := rotatingLayers (1/19) 0 (R s) (P s)

/-- Reflect each site to an arbitrarily distant, positive point. -/
theorem kernelPositive (i : CubicSite) : 0 < c19SliceKernel i := by
  have inj : Function.Injective (fun b : ℕ => mirror b i) := by
    intro a b h
    have e := congrFun h 1
    simp [mirror] at e
    omega
  have far := c19_slice_kernel_asymptotic.comp inj.tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at far
  obtain ⟨b,hb,hj,hi⟩ := ((far.eventually_const_lt
    (by positivity : (0:ℝ) < 1/(4*Real.pi))).and
    ((eventually_gt_atTop (0:ℕ)).and (eventually_gt_atTop (lateral i).toNat))).exists
  exact (pos_of_mul_pos_right hb (lattice_radius_nonnegative (mirror b i))).trans
    (greenOrder (by omega : (0:ℤ) < b) i (by omega))

theorem rowLaw (s : ℝ) (i : CubicSite) (h : 0 < R s i) (p : ℝ) :
    12*radialLaplacian infiniteGeometry (R s) i + (w ((R s i)^2)+p-0)*R s i = 0 ↔
    p = P s i := by
  have e : radialLaplacian infiniteGeometry (R s) i = -s * source i := by
    have g : radialLaplacian infiniteGeometry c19SliceKernel i = source i :=
      c19_slice_kernel_fundamental i
    rw [← g,radialLaplacian,radialLaplacian,Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by unfold R; ring
  rw [e,P]
  field_simp [h.ne']
  constructor <;> intro u <;> linarith only [u]

theorem outerMatter (s : ℝ) (i : CubicSite) (hi : i ≠ 0) :
    P s i / 361 = 3 * (1 - R s i ^ 2 / 361)^5 := by
  rw [P,source,ite_eq_right hi,w]
  ring

theorem emptyControl (i : CubicSite) : R 0 i = 19 ∧ P 0 i = 0 := by
  norm_num [R,P,w]

end LightDeflection.EmptyFar
