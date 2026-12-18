import LightDeflection.TwoHop
import LightDeflection.SourceSlope
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology


variable (j i : CubicSite)

def pathBase (d : C19Neighbor) := pathMass j i d *
  (if depth j < depth (nb i d) then 1 + Stage2.bath/361 else 1)

def pathRate (d : C19Neighbor) := pathMass j i d *
  (if depth j < depth (nb i d) then (matterSlope i + matterSlope (nb i d))/2/361 else 0)

def powerRate := Complex.normSq (launchGain j) *
  (2 * (∑ d, pathBase j i d) * (∑ d, pathRate j i d))

theorem realPaths (s : ℝ) :
    (pathsTo j i s).re = ∑ d, pathMass j i d *
    (if depth j < depth (nb i d) then 1 + overlap i (nb i d) s /361 else 1) := by
  rw [pathsTo,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : depth j < depth (nb i d) <;>
    simp [bathAt,h,yc,overlap,dotR,Complex.mul_re,Complex.mul_im,div_eq_mul_inv]

theorem startPaths :
    (pathsTo j i 0).re = ∑ d, pathBase j i d ∧ (pathsTo j i 0).im = 0 := by
  constructor
  · simp only [realPaths,pathBase,overlapZero]
  · rw [pathsTo,Complex.im_sum]
    apply Finset.sum_eq_zero
    intro d _
    by_cases h : depth j < depth (nb i d) <;>
      simp [bathAt,h,yc,sameMatter (nb i d) i,Complex.mul_im,Complex.mul_re,div_eq_mul_inv]
    ring_nf
    simp

theorem pathDifferential : HasDerivAt (fun s => (pathsTo j i s).re) (∑ d, pathRate j i d) 0 := by
  simp_rw [realPaths]
  apply HasDerivAt.fun_sum
  intro d _
  unfold pathRate
  by_cases h : depth j < depth (nb i d)
  · simp only [h,ite_true]
    exact (((allOverlap i (nb i d)).div_const 361).const_add 1).const_mul _
  · simp only [h,ite_false,mul_zero]
    exact hasDerivAt_const _ _

theorem powerDifferential (h : depth j + 2 ≤ depth i) (side : lateral i ≠ lateral j) :
    HasDerivAt (fun s => Complex.normSq (launchField j s 3 i)) (powerRate j i) 0 := by
  have m (l) : DifferentiableAt ℝ (matter2 l) 0 := (orbitSmooth 2).2 l 2
  have r (l) : DifferentiableAt ℝ (bathAt j l) 0 := by
    by_cases g : depth j < depth l
    · simpa only [show bathAt j l = matter2 l from funext fun _ => ite_eq_left g] using m l
    · simp only [show bathAt j l = fun _ => 0 from funext fun _ => ite_eq_right g]
      exact differentiableAt_const _
  have dif : DifferentiableAt ℝ (fun s => (pathsTo j i s).im) 0 := by
    simp only [pathsTo,Complex.im_sum]
    apply DifferentiableAt.fun_sum
    intro d _
    simp only [yc,div_eq_mul_inv,Complex.add_im,Complex.mul_im,Complex.mul_re,
      Complex.star_def,Complex.conj_re,Complex.conj_im]
    fun_prop
  have val := (((pathDifferential j i).pow 2).add (dif.hasDerivAt.pow 2)).const_mul
    (Complex.normSq (launchGain j))
  simp only [(startPaths j i).1,(startPaths j i).2, Nat.cast_ofNat,
    show 2-1=1 by rfl,pow_one,mul_zero,zero_mul,add_zero] at val
  apply HasDerivAt.congr_of_eventuallyEq val
  filter_upwards [environment] with s hs
  rw [thirdLayer hs.1 h side,Complex.normSq_mul]
  simp [Complex.normSq_apply,sq]

end LightDeflection.Dynamic.Flyby.Modes
