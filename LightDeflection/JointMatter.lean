import LightDeflection.PushSpring
noncomputable section
namespace LightDeflection.Joint
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000
open LightDeflection.Dynamic.Flyby LightDeflection.Matter

/-- Reconstruct the change of the matter charge at a site from χ alone.
No initial matching between the two phase charges is required. -/
def increment (q : History) (n : ℕ) (i : CubicSite) :=
  regulatorQ (q (n+1)) (q (n+2)) i - regulatorQ (q n) (q (n+1)) i +
    (2/19)*spring (q (n+1)) i

def motionStep (A : Patch) (u : Shape) (q r : History) (n : ℕ) :=
  (∑ i ∈ reach A (n+1), u i * (increment q n i - increment r n i)) / amount A q r

variable {A : Patch} {q r : History}

theorem localChange (h : Dressed q r A) (n : ℕ) (i : CubicSite) :
    increment q n i - increment r n i = excess q r (n+1) i - excess q r n i := by
  have d := separationStep h n i
  unfold cloudExcess at d
  unfold increment
  linarith only [d]

theorem probeStep (h : Dressed q r A) (u : Shape) (n : ℕ) :
    motionStep A u q r n = Matter.center u A q r (n+1) - Matter.center u A q r n := by
  have c := fullMoment h (reachMono A (Nat.le_succ n)) u
  unfold motionStep Matter.center
  rw [← c,← sub_div]
  simp only [Matter.moment,← Finset.sum_sub_distrib,localChange h,mul_sub]

/-- All interior times cancel. Only the two endpoint velocities remain. -/
def endpointChange (A : Patch) (u : Shape) (q r : History) (m N : ℕ) :=
  (motionStep A u q r (m+N) - motionStep A u q r m) / H

theorem accumulatedBody (h : Dressed q r A) (u : Shape) (m N : ℕ) :
    (∑ n ∈ Finset.range N, accel (Matter.center u A q r) (m+n)) =
      endpointChange A u q r m N := by
  induction N with
  | zero => simp [endpointChange]
  | succ N ih =>
    rw [Finset.sum_range_succ,ih]
    simp only [endpointChange,probeStep h,accel,← Nat.add_assoc]
    ring

end LightDeflection.Joint
