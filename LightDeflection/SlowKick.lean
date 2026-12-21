import LightDeflection.ClockTest
import LightDeflection.Oscillation
noncomputable section
namespace LightDeflection.Receiver
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic hiding ratio
open LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes hiding A B
open LightDeflection.PulseSpeed
open LightDeflection.MaxwellReuse
open LightDeflection.PulseComparison
set_option maxHeartbeats 1200000
open LightDeflection.EntranceTiming

def incomingTurn (p : Shot) := circle (-(Wave.phaseStep LightDeflection.Dynamic.direction p.e))
def changes (p : Shot) (m N : ℕ) :=
  variation (incomingTurn p) (fun k => chiDrive (p.run (k+1)) (p.station m)) m N +
  variation (incomingTurn p) (fun k => psiDrive (p.run (k+1)) (p.station m)) m N

theorem separation {z w : ℂ} (hi : 0.36 < z.im) (small : |w.im| < 0.06) :
    0.3 ≤ ‖z-w‖ ∧ 0.3 ≤ ‖star z-w‖ := by
  have a := Complex.im_le_norm (z-w)
  have b := Complex.im_le_norm (w-star z)
  rw [norm_sub_rev w] at b
  rw [Complex.sub_im] at a b
  rw [show (star z).im = -z.im by simp] at b
  constructor <;> linarith [(abs_lt.mp small).1,(abs_lt.mp small).2]

theorem smallTurn (p : ℕ → Shot) (meshLaw : Tendsto (fun m => (p m).e) atTop (𝓝 0)) :
    ∀ᶠ m in atTop, |(incomingTurn (p m)).im| < 0.06 := by
  have u := (Wave.phase_derivative LightDeflection.Dynamic.direction).continuousAt.tendsto.comp meshLaw
  rw [Wave.step_zero] at u
  have s := (Real.continuous_sin.continuousAt.tendsto.comp u.neg).abs
  rw [neg_zero, Real.sin_zero,abs_zero] at s
  exact s.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 0.06))

theorem suppressed (p : Shot) (turn : |(incomingTurn p).im| < 0.06)
    {m N : ℕ} (le : m ≤ N) :
    0.3*p.tailScore m N ≤ 2*changes p m N := by
  obtain ⟨a,b⟩ := separation alphaBounds.2.2.1 turn
  obtain ⟨c,d⟩ := separation (z:=beta) (by linarith [betaBounds.2]) turn
  rw [Shot.tailScore,wakeAt,changes,mul_add,mul_add]
  exact add_le_add (gapPair reference_rotors.1 _ _ le a b)
    (gapPair reference_rotors.2.1 _ _ le c d)

theorem requiredChange (p : ℕ → Shot) (meshLaw : Tendsto (fun m => (p m).e) atTop (𝓝 0))
    (deadline : ℕ → ℝ) (h : reaches p deadline Shot.read) :
    reaches p deadline changes := by
  obtain ⟨δ,d,t⟩ := (thresholdTest p deadline).mp h
  refine ⟨0.15*δ,by positivity,?_⟩
  filter_upwards [t,smallTurn p meshLaw] with m w g
  obtain ⟨N,hn,b,e⟩ := w
  exact ⟨N,hn,b,by linarith only [e,suppressed (p m) g hn]⟩

end LightDeflection.Receiver
