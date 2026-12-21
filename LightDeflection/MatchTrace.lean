import LightDeflection.MatchRead
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def fromSpring (n z : ℕ) := carryRead (springRead n z)
def fromReturn (n z : ℕ) := carryRead (returnRead n z)

theorem splitPulse (n m k : ℕ) (hn : 0 < n) (hm : 0 < m) :
    (radius0:ℂ) * transC n (k+1) (2*m) =
    fromSpring n (2*m) k + fromReturn n (2*m) k := by
  unfold fromSpring fromReturn
  induction k with
  | zero =>
    rw [readRecurrence _ _ _ hn hm,(notYet n m 0 hn hm (by omega) _ le_rfl).1]
    simp [carryRead]
  | succ k ih =>
    rw [readRecurrence _ _ _ hn hm,ih,carryStep,carryStep]
    ring

theorem readPower (n m k : ℕ) (hn : 0 < n) (hm : 0 < m) :
    Complex.normSq (fromSpring n (2*m) k + fromReturn n (2*m) k) +
      radius0^2 * Complex.normSq (transP n (k+1) (2*m)) =
    radius0^2 * linePower n m k := by
  rw [← splitPulse _ _ _ hn hm,map_mul,Complex.normSq_ofReal]
  simp only [linePower,signalPower,transC,transP,valueAt,pow_two,mul_add]

def picked (f : ℕ → ℂ) (n k : ℕ) (z : ℤ) := dotR (f k) (behind n k z)

theorem readFlux (n m k : ℕ) (hn : 0 < n) (hm : 0 < m) :
    picked (fromSpring n (2*m)) n k (2*m) + picked (fromReturn n (2*m)) n k (2*m) =
    radius0 * direct n k (2*m) := by
  have e (a b c : ℂ) : dotR a c + dotR b c = dotR (a+b) c := by simp [dotR,add_mul]
  rw [picked,picked,e,← splitPulse _ _ _ hn hm,direct]
  simp [transC,dotR,Complex.mul_re,Complex.mul_im]
  ring

end LightDeflection.Receiver
