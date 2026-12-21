import LightDeflection.PushSpring
import LightDeflection.CarrierHeading
noncomputable section
namespace LightDeflection.Joint
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000
open LightDeflection.Dynamic.Flyby LightDeflection.Matter

def phaseLink (v b : ℂ) := (star v * b).im
def mismatch (ω : ℝ) (u v w : ℂ) := w-u-(ω:ℂ)*Complex.I*v
def crossTerm (ω : ℝ) (u v w a b c : ℂ) :=
  (dotR b (mismatch ω u v w) - dotR v (mismatch ω a b c))/2
def gap (u a : ℂ) := (Complex.normSq a - Complex.normSq u)/4

theorem splitLink (ω : ℝ) (u v w a b c : ℂ) :
    Carrier.flux u v w a b c = ω*phaseLink v b +
      crossTerm ω u v w a b c + (gap w c - gap u a) := by
  simp [Carrier.flux,phaseLink,crossTerm,mismatch,gap,dotR,Complex.mul_re,Complex.mul_im]
  ring

def sideBand (x y : ℕ → ℂ) (n : ℕ) :=
  gap (x n) (y n) + gap (x (n+1)) (y (n+1))

def integrated (ω : ℝ) (x y : ℕ → ℂ) (N : ℕ) :=
  ω*(∑ n ∈ Finset.range N, phaseLink (x (n+1)) (y (n+1))) +
  (∑ n ∈ Finset.range N, crossTerm ω (x n) (x (n+1)) (x (n+2)) (y n) (y (n+1)) (y (n+2))) +
  (sideBand x y N - sideBand x y 0)

theorem collapsed (ω : ℝ) (x y : ℕ → ℂ) (N : ℕ) :
    (∑ n ∈ Finset.range N, Carrier.flux (x n) (x (n+1)) (x (n+2)) (y n) (y (n+1)) (y (n+2))) =
      integrated ω x y N := by
  induction N with
  | zero => simp [integrated]
  | succ N ih =>
    rw [Finset.sum_range_succ,ih,splitLink ω]
    simp only [integrated,Finset.sum_range_succ,sideBand]
    ring

def linkRecord (ω : ℝ) (q : History) (N : ℕ) : Flyby.Bond := fun i d =>
  c19Weight d * integrated ω (fun n => Carrier.amp q n i) (fun n => Carrier.amp q n (nb i d)) N

theorem acrossEq (ω : ℝ) (j : Run) (s : ℝ) (N : ℕ) :
    Carrier.across j s N = linkRecord ω (lit j s) N := by
  funext i d
  unfold Carrier.across linkRecord
  rw [← collapsed,Finset.mul_sum]
  rfl

theorem planeEq (ω : ℝ) (j : Run) (s : ℝ) (N : ℕ) (t : ℤ) (w : Flyby.Bond) :
    Carrier.net j s N t w = plane (reach j.A (N+1)) t w (linkRecord ω (lit j s) N) := by
  rw [Carrier.net,acrossEq ω]

end LightDeflection.Joint
