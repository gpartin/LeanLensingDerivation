import LightDeflection.SourceSlope
import LightDeflection.OccupiedLaunch
import LightDeflection.Split
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

/-- Matter oscillator load on the same point background as the lens. -/
def load (i : CubicSite) (s : ℝ) := rad s i ^ 2 + pop s i
def M := χref^2 + bath
def H : ℝ := (1/19)^2
def g := χref^2 * (1-Stage2.slope)
def U := H*M*(1-H*M/4)
def dclock (i : CubicSite) := c19SliceKernel i / χref
def turn (i : CubicSite) (s : ℝ) := 1 - H*load i s / 2
def pitch (i : CubicSite) (s : ℝ) := Real.sqrt (1 - (turn i s)^2)
def C := 1 - H*M/2
def S := Real.sqrt U

theorem turnZero (i : CubicSite) : turn i 0 = C := by
  simp [turn,C,load,M,rad,pop,population,radius,K]

theorem sinLaw : 1-C^2 = U := by unfold C U; ring

theorem pitchZero (i : CubicSite) : pitch i 0 = S := by rw [pitch,turnZero,sinLaw]; rfl

theorem rangeU : 0.644 < U ∧ U < 0.645 := by
  norm_num [U,H,M,bath,Stage2.slope,w]

theorem positiveS : 0 < S := Real.sqrt_pos.mpr (by linarith [rangeU.1] : 0 < U)

theorem Ssq : S^2 = U := Real.sq_sqrt (by linarith [rangeU.1])

theorem turnSlope (i : CubicSite) (hi : i ≠ 0) :
    HasDerivAt (turn i) (H*g*dclock i) 0 := by
  have r : HasDerivAt (fun s => rad s i ^ 2) (R1 i) 0 :=
    (regRate i).congr_of_eventuallyEq (normReg i).symm
  have p : HasDerivAt (fun s => pop s i) (P1 i) 0 :=
    (matterRate i hi).congr_of_eventuallyEq (normMatter i).symm
  convert (((r.add p).const_mul H).div_const 2).const_sub 1 using 1
  · rfl
  · unfold R1 P1 g dclock
    ring

theorem pitchSlope (i : CubicSite) (hi : i ≠ 0) :
    HasDerivAt (pitch i) (-C*(H*g*dclock i)/S) 0 := by
  have e : 1 - turn i 0 ^ 2 ≠ 0 := by rw [turnZero,sinLaw]; linarith [rangeU.1]
  convert (((turnSlope i hi).pow 2).const_sub 1).sqrt e using 1
  · rfl
  · rw [Pi.pow_apply,turnZero,sinLaw]
    unfold S
    ring

theorem rotorMatch (i : CubicSite) :
    ∀ᶠ s : ℝ in 𝓝 0, V2.harmonicPhaseStep (1/19) (load i s) =
      (⟨turn i s,pitch i s⟩ : ℂ) := by
  have l : load i 0 = M := by simp [load,M,rad,pop,population,radius,K]
  have co : ContinuousAt (fun s => V2.centeredPhaseRateSq (1/19) (load i s)) 0 := by
    unfold V2.centeredPhaseRateSq load rad pop population radius w
    fun_prop (disch := norm_num)
  have pos : 0 < V2.centeredPhaseRateSq (1/19) (load i 0) := by
    rw [l]; exact background_interior.2.2.2
  filter_upwards [co.eventually (lt_mem_nhds pos)] with s hs
  apply Complex.ext
  · rfl
  · change 1/19 * Real.sqrt (V2.centeredPhaseRateSq (1/19) (load i s)) = _
    change 0 < V2.centeredPhaseRateSq (1/19) (load i s) at hs
    have eq : 1 - turn i s ^2 = (1/19:ℝ)^2 * V2.centeredPhaseRateSq (1/19) (load i s) := by
      unfold turn H V2.centeredPhaseRateSq; ring
    simp [pitch,eq,Real.sqrt_mul,Real.sqrt_sq]
end LightDeflection.Matter
