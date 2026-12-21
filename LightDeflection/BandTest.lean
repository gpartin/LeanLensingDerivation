import LightDeflection.SlowKick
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

/-- The earlier π/3 carrier and all smaller symbols, without taking a limit. -/
theorem realGap {z w : ℂ} (lo : 350/361 ≤ w.re) (hi : z.re ≤ 0.93) :
    0.039 ≤ ‖z-w‖ ∧ 0.039 ≤ ‖star z-w‖ := by
  have a := Complex.re_le_norm (w-z)
  have b := Complex.re_le_norm (w-star z)
  rw [norm_sub_rev w] at a b
  rw [Complex.sub_re] at a b
  rw [show (star z).re = z.re by simp] at b
  constructor <;> linarith

theorem band (p : Shot) (small : symbol p.e ≤ 22) {m N : ℕ} (le : m ≤ N) :
    0.039*p.tailScore m N ≤ 2*changes p m N := by
  have lo : 350/361 ≤ (incomingTurn p).re := by
    have f := Wave.phase_exact Modes.ray p.e
    change 2*(1-Real.cos (Wave.phaseStep Modes.ray p.e)) = dt^2*symbol p.e at f
    change 350/361 ≤ Real.cos (-(Wave.phaseStep Modes.ray p.e))
    rw [Real.cos_neg]
    unfold dt at f
    linarith
  obtain ⟨a,b⟩ := realGap lo alphaBounds.2.1.le
  obtain ⟨c,d⟩ := realGap (z:=beta) lo (by linarith [betaBounds.1])
  rw [Shot.tailScore,wakeAt,changes,mul_add,mul_add]
  exact add_le_add (gapPair reference_rotors.1 _ _ le a b)
    (gapPair reference_rotors.2.1 _ _ le c d)

theorem varyingNecessary (p : ℕ → Shot) (small : ∀ᶠ m in atTop, symbol (p m).e ≤ 22)
    (deadline : ℕ → ℝ) (h : reaches p deadline Shot.read) :
    reaches p deadline changes := by
  obtain ⟨δ,d,t⟩ := (thresholdTest p deadline).mp h
  refine ⟨0.0195*δ,by positivity,?_⟩
  filter_upwards [t,small] with m w g
  obtain ⟨N,hn,b,e⟩ := w
  exact ⟨N,hn,b,by linarith only [e,band (p m) g hn]⟩

theorem noAccumulation (p : ℕ → Shot) (deadline : ℕ → ℝ)
    (small : ∀ᶠ m in atTop, symbol (p m).e ≤ 22)
    (faint : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ N, m ≤ N →
      (p m).time m N ≤ deadline m → changes (p m) m N ≤ ε*(p m).scale) :
    ¬reaches p deadline Shot.read := by
  intro h
  obtain ⟨δ,d,t⟩ := varyingNecessary p small deadline h
  obtain ⟨m,w,g⟩ := (t.and (faint (δ/2) (by positivity))).exists
  obtain ⟨N,hn,b,e⟩ := w
  linarith only [g N hn b,e,mul_pos d (p m).positive]

/-- A sufficient test with one signed component alone. Negative contributions
are retained. There is no assumption about the other three channels. -/
def projected (p : Shot) (m N : ℕ) :=
  (∑ k ∈ Finset.Ico m N, star alpha^(k+1) * chiDrive (p.run (k+1)) (p.station m)).re

theorem coherent (p : ℕ → Shot) (deadline : ℕ → ℝ)
    (h : reaches p deadline projected) : reaches p deadline Shot.read := by
  apply (thresholdTest p deadline).mpr
  obtain ⟨δ,d,t⟩ := h
  refine ⟨δ,d,?_⟩
  filter_upwards [t] with m w
  obtain ⟨N,hn,b,e⟩ := w
  refine ⟨N,hn,b,e.trans ?_⟩
  unfold projected Shot.tailScore wakeAt later
  rw [interval alpha _ hn]
  exact (Complex.re_le_norm _).trans ((le_add_of_nonneg_right (norm_nonneg _)).trans
    (le_add_of_nonneg_right (add_nonneg (norm_nonneg _) (norm_nonneg _))))

end LightDeflection.Receiver
