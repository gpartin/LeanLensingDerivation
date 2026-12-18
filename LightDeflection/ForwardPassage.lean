import LightDeflection.RightCompletion
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Aperture
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (r : Run) (t : ℤ) (w : Bond)

theorem directionStart (s : ℝ) : direction r plus t w s 0 = 0 := by
  simp [direction,plane,selected]

theorem rateStart : forwardRate r t w 0 = 0 := by
  simp [forwardRate,plane,selectedRate]

def totalRate := ∑' n, increments (forwardRate r t w) n

theorem forwardComplete {B : ℕ → ℝ} {z : ℝ}
    (base : Tendsto (direction r plus t w 0) atTop (𝓝 z))
    (h : Controls (direction r plus t w) B) :
    (∀ᶠ s in 𝓝[>] (0:ℝ), Tendsto (direction r plus t w s) atTop
      (𝓝 (completion (direction r plus t w) z s))) ∧
    Right (completion (direction r plus t w) z) (totalRate r t w) ∧
    ∀ N, |totalRate r t w - forwardRate r t w N| ≤ ∑' n, B (n+N) := by
  obtain ⟨a,b,c⟩ := completeRight base (directionStart r t w) h (forwardRight r t w)
  exact ⟨a,b,rateError h.1 c (rateStart r t w)⟩

/-- These estimates concern differences from the strength-zero readings.
No smoothness assumption is imposed at zero-current bonds. -/
structure PassageRight (b : ℤ) where
  power : ℝ
  base : Tendsto (direction r plus t mass 0) atTop (𝓝 power)
  positive : 0 < power
  fluxBound : ℕ → ℝ
  armBound : ℕ → ℝ
  flux : Controls (direction r plus t mass) fluxBound
  arm : Controls (direction r plus t (offset b)) armBound

variable {r t} {b : ℤ}
namespace PassageRight
variable (h : PassageRight r t b)

theorem zeroMoment (sym : reflected b r.A = r.A) :
    Tendsto (direction r plus t (offset b) 0) atTop (𝓝 0) := by
  simpa only [show direction r plus t (offset b) 0 = fun _ => 0 from
    funext (directionZero r plus sym t)] using (tendsto_const_nhds (x:=(0:ℝ)) :
      Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))

def whole (sym : reflected b r.A = r.A) : Reading where
  flux := completion (direction r plus t mass) h.power
  moment := completion (direction r plus t (offset b)) 0
  rate := totalRate r t (offset b)
  powerLimit := rightContinuous (forwardComplete _ _ _ h.base h.flux).2.1
  zero := by simp [completion]
  linear := (forwardComplete _ _ _ (zeroMoment sym) h.arm).2.1

theorem bright (sym : reflected b r.A = r.A) : 0 < (h.whole sym).flux 0 := by
  simpa [whole,completion] using h.positive

theorem arrival (sym : reflected b r.A = r.A) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Tendsto (fun n =>
      direction r plus t (offset b) s n / direction r plus t mass s n)
      atTop (𝓝 ((h.whole sym).centerAt s)) := by
  filter_upwards [(forwardComplete _ _ _ h.base h.flux).1,
    (forwardComplete _ _ _ (zeroMoment sym) h.arm).1,
    (h.whole sym).powerLimit.eventually_const_lt (h.bright sym)] with s pf pm pos
  exact pm.div pf pos.ne'

end PassageRight
end LightDeflection.Dynamic.Flyby.Aperture
