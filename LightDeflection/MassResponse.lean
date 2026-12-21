import LightDeflection.MassScale
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

def tuned (i : CubicSite) (s : ℝ) : ℂ := ⟨turn i s,pitch i s⟩
def uniform (_ : CubicSite) (_ : ℝ) : ℂ := ⟨C,S⟩

def skewPhase (d : CubicSite → ℝ → ℂ) (i j : CubicSite) (s : ℝ) :=
  (2*turn i s - (d i s).re)*(d j s).im - (d i s).im*(2*turn j s - (d j s).re)

/-- First matter flux per bond weight, ambient charge and elapsed native tick,
in the limit of vanishing probe amplitude. -/
def reading (d : CubicSite → ℝ → ℂ) (i j : CubicSite) (s : ℝ) :=
  -(rad s i * rad s j / 361) * skewPhase d i j s / S

def localScale := X * H * g / U
def fixedScale := 2 * X * H * g

theorem adjusted (i j : CubicSite) (hi : i ≠ 0) (hj : j ≠ 0) :
    HasDerivAt (skewPhase tuned i j) (-(H*g)*(dclock j-dclock i)/S) 0 := by
  have e : skewPhase tuned i j = fun s => turn i s * pitch j s - pitch i s * turn j s := by
    funext s
    simp [skewPhase,tuned,two_mul]
  rw [e]
  convert ((turnSlope i hi).mul (pitchSlope j hj)).sub
    ((pitchSlope i hi).mul (turnSlope j hj)) using 1
  · simp only [turnZero,pitchZero]
    field_simp [positiveS.ne']
    have p : C^2+S^2=1 := by linarith [Ssq,sinLaw]
    linear_combination H*g*(dclock j-dclock i)*p

theorem commonStart (i j : CubicSite) (hi : i ≠ 0) (hj : j ≠ 0) :
    HasDerivAt (skewPhase uniform i j) (-(2*H*g*S)*(dclock j-dclock i)) 0 := by
  convert ((((turnSlope i hi).const_mul 2).sub_const C).mul_const S).sub
    ((((turnSlope j hj).const_mul 2).sub_const C).const_mul S) using 1
  · rfl
  · ring

theorem response (d : CubicSite → ℝ → ℂ) (i j : CubicSite) (r : ℝ)
    (zero : skewPhase d i j 0 = 0) (h : HasDerivAt (skewPhase d i j) r 0) :
    HasDerivAt (reading d i j) (-X*r/S) 0 := by
  have dr (l : CubicSite) : HasDerivAt (fun s => rad s l) (-c19SliceKernel l) 0 := by
    simpa [rad,radius] using! (((hasDerivAt_id' (0:ℝ)).mul_const (c19SliceKernel l)).const_sub χref)
  convert (((((dr i).mul (dr j)).div_const 361).neg).mul h).div_const S using 1
  · rfl
  · simp [zero,rad,radius,X]
    ring

theorem twoReadings (i j : CubicSite) (hi : i ≠ 0) (hj : j ≠ 0) :
    HasDerivAt (reading tuned i j) (localScale*(dclock j-dclock i)) 0 ∧
    HasDerivAt (reading uniform i j) (fixedScale*(dclock j-dclock i)) 0 := by
  have a := response _ i j _ (by simp [skewPhase,tuned,turnZero,pitchZero]; ring) (adjusted i j hi hj)
  have b := response _ i j _ (by simp [skewPhase,uniform,turnZero]; ring) (commonStart i j hi hj)
  constructor
  · convert a using 1
    rw [localScale,← Ssq]
    field_simp [positiveS.ne']
  · convert b using 1
    unfold fixedScale
    field_simp [positiveS.ne']
end LightDeflection.Matter
