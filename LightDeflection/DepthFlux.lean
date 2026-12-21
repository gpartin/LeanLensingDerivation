import LightDeflection.LineRecord
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

def valueAt (n k : ℕ) (z : ℤ) := (lineRun n k).chi z 0
def pairFlow (n k : ℕ) (z w : ℤ) :=
  Carrier.flux (valueAt n k z) (valueAt n (k+1) z) (valueAt n (k+2) z)
    (valueAt n k w) (valueAt n (k+1) w) (valueAt n (k+2) w)

theorem pairFlip (n k : ℕ) (z w : ℤ) : pairFlow n k z w = -pairFlow n k w z := by
  unfold pairFlow Carrier.flux
  ring

/-- Net signed transverse carrier flux per planar cell through the cut
between depths z-1 and z. The long diagonal links cross two cuts. -/
def through (n k : ℕ) (z : ℤ) :=
  8*pairFlow n k z (z-1) + pairFlow n k z (z-2) + pairFlow n k (z+1) (z-1)

theorem layerSum (f : ℤ → ℝ) (i : CubicSite) :
    (∑ d : C19Neighbor, c19Weight d * f (depth (nb i d))) =
      6*f (depth i) + 8*(f (depth i-1)+f (depth i+1)) + f (depth i-2) + f (depth i+2) := by
  simp_rw [stepDepth]
  norm_num [c19Weight,c19Coord,C19Neighbor,Fin.sum_univ_succ,sub_eq_add_neg]
  ring

theorem divergence (n k : ℕ) (i : CubicSite) :
    (∑ d : C19Neighbor, c19Weight d * pairFlow n k (depth i) (depth (nb i d))) =
      through n k (depth i) - through n k (depth i+1) := by
  rw [layerSum (pairFlow n k (depth i))]
  generalize depth i = z
  unfold through
  rw [show z+1-1=z by omega,show z+1-2=z-1 by omega, show z+1+1=z+2 by omega]
  linarith only [pairFlip n k z z,pairFlip n k z (z+1),pairFlip n k z (z+2)]

end LightDeflection.Receiver
