import LightDeflection.BodyCone
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

abbrev Layer := CubicSite → ℝ → ℂ

/-- Extend the two linearized rows causally. The values supplied at
the pole cannot affect the protected window. -/
def extendPair (a b : Layer × Layer) : ℕ → Layer × Layer
  | 0 => a
  | 1 => b
  | n+2 =>
    let u := extendPair a b n
    let y := extendPair a b (n+1)
    let z := forcing (fun _ => y.1) (fun _ => y.2) (n+1)
    (fun i s => ↑(2*turn i s) * y.1 i s - u.1 i s +
      (2/361^2:ℂ) * (star (axialC (n+1) i s) * z i s),
     fun i s => (2-(K:ℂ)/361) * y.2 i s - u.2 i s -
      (2/361:ℂ) * stencil y.2 i s -
      (2/361^2:ℂ) * (star (axialP (n+1) i s) * z i s))

theorem hasTangent (A : Patch) : ∃ e v, Tangent e v A := by
  refine ⟨fun n => (extendPair 0 0 n).1,fun n => (extendPair 0 0 n).2,?_⟩
  constructor
  · intro i _ _
    exact ⟨silentZero,silentZero,silentZero,silentZero⟩
  · intro n i _ s
    rw [extendPair]
    rfl
  · intro n i _ s
    rw [extendPair]
    rfl

set_option maxHeartbeats 800000 in
theorem localRotor {i : CubicSite} (hi : i ≠ 0) (n : ℕ) :
    ∀ᶠ s : ℝ in 𝓝 0, (tuned i s)^(n+2) =
      ↑(2*turn i s) * (tuned i s)^(n+1) - (tuned i s)^n := by
  have u : 0 < 1 - turn i 0 ^2 := by
    rw [turnZero,sinLaw]
    linarith [rangeU.1]
  have c : ContinuousAt (fun s => 1-turn i s ^2) 0 := by
    exact ((turnSlope i hi).pow 2).const_sub 1 |>.continuousAt
  filter_upwards [c.eventually (lt_mem_nhds u)] with s hs
  have p : pitch i s ^2 = 1 - turn i s ^2 := Real.sq_sqrt (le_of_lt hs)
  have z : tuned i s ^ 2 = ↑(2*turn i s) * tuned i s - 1 := by
    apply Complex.ext <;> simp [tuned,pow_two,Complex.mul_re,Complex.mul_im]
    · nlinarith
    · ring
  rw [pow_add,z,pow_succ]
  ring

theorem clockMatch (n : ℕ) (i : CubicSite) (s : ℝ) :
    (history s n).chi i 2 = axialC n i s := by
  change V2.clockAmplitude 1 (1/19) K n * ((rad s i:ℂ)*haloDirection 2) = _
  simp [V2.clockAmplitude,haloDirection,basis,axialC]
  left
  rw [LeanMetric.alpha,Flyby.Modes.base.2.1]
  congr 1
  apply Complex.ext <;> simp [LeanMetric.rotor,LeanMetric.dt,V2.harmonicPhaseStep,V2.centeredPhaseRateSq]

end LightDeflection.Matter
