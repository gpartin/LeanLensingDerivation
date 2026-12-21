import LightDeflection.WakeSquare
import LightDeflection.WakeStep
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def baseAt (q : History) (k : ℕ) (i : CubicSite) :=
  basePower ((q (k+1)).chi i 2) ((q (k+1)).psi i 2) (plainC q k i) (plainP q k i)
def sideAt (q : History) (k : ℕ) (i : CubicSite) :=
  sidePower ((q (k+1)).chi i 2) ((q (k+1)).psi i 2) (plainC q k i) (plainP q k i) (shiftArea q k i)

theorem splitReading (n m k : ℕ) :
    linePower n m (k+1) =
      baseAt (planeHistory n) k (axisCell (2*m)) +
      sideAt (planeHistory n) k (axisCell (2*m)) := by
  let i := axisCell (2*m)
  let q := planeHistory n
  have a : depth i = 2*(m:ℤ) := by unfold i; rw [axisDepth]; norm_num
  have s : linePower n m (k+1) = signalPower ((lineRun n (k+2)).chi (depth i))
      ((lineRun n (k+2)).psi (depth i)) := by rw [a]; rfl
  rw [s]
  change Complex.normSq ((planeHistory n (k+2)).chi i 0) +
    Complex.normSq ((planeHistory n (k+2)).psi i 0) = _
  rw [(planeNext n k i).1,(planeNext n k i).2]
  exact splitSquares ((q (k+1)).chi i 2) ((q (k+1)).psi i 2)
    (plainC q k i) (plainP q k i) (shiftArea q k i)

def wakeTotal (f : History → ℕ → CubicSite → ℝ) (n m : ℕ) :=
  pitchStep n * ∑ k ∈ Finset.Ico m (76*n), f (planeHistory n) k (axisCell (2*m))

theorem wakeExact (n m : ℕ) (h : m ≤ 2*n) :
    afterAt 76 n m = wakeTotal baseAt n m + wakeTotal sideAt n m := by
  rw [lateEq 76 n m h (by omega),latePower,wakeTotal,wakeTotal,← mul_add,← Finset.sum_add_distrib]
  apply congrArg (pitchStep n * ·)
  apply Finset.sum_congr rfl
  intro k hk
  have u := (Finset.mem_Ico.mp hk).2
  rw [powerExact h (by omega),splitReading]

theorem wakeLower (n m : ℕ) (h : m ≤ 2*n) :
    wakeTotal baseAt n m ≤ afterAt 76 n m := by
  rw [wakeExact n m h]
  unfold wakeTotal sideAt
  exact le_add_of_nonneg_right (mul_nonneg (by unfold pitchStep PulseSpeed.mesh; positivity)
    (Finset.sum_nonneg fun _ _ => sidePositive ..))

end LightDeflection.Receiver
