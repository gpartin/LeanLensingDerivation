import LightDeflection.MassCalibration
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

/-- Relative phase on a link in the matched exterior solution. -/
def beat (i j : CubicSite) (s : ℝ) := star (tuned i s) * tuned j s

theorem beatZero (i j : CubicSite) : beat i j 0 = 1 := by
  apply Complex.ext <;> simp [beat,tuned,turnZero,pitchZero,Complex.mul_re,Complex.mul_im]
  · linarith [Ssq,sinLaw]
  · ring

theorem beatRate (i j : CubicSite) (hi : i ≠ 0) (hj : j ≠ 0) (n : ℕ) :
    HasDerivAt (fun s => ((beat i j s)^n).re) 0 0 ∧
    HasDerivAt (fun s => ((beat i j s)^n).im)
      (n * (-(H*g)*(dclock j-dclock i)/S)) 0 := by
  have re : HasDerivAt (fun s => (beat i j s).re) 0 0 := by
    convert ((turnSlope i hi).mul (turnSlope j hj)).add
      ((pitchSlope i hi).mul (pitchSlope j hj)) using 1
    · funext s
      simp [beat,tuned,Complex.mul_re]
    · simp only [turnZero,pitchZero]
      field_simp [positiveS.ne']
      ring
  have im : HasDerivAt (fun s => (beat i j s).im) (-(H*g)*(dclock j-dclock i)/S) 0 := by
    rw [show (fun s => (beat i j s).im) = skewPhase tuned i j by
      funext s; simp [beat,tuned,Complex.mul_im,skewPhase]; ring]
    exact adjusted i j hi hj
  induction n with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_mul]
    exact ⟨hasDerivAt_const _ _,hasDerivAt_const _ _⟩
  | succ n ih =>
    constructor
    · simp only [pow_succ,Complex.mul_re]
      convert (ih.1.mul re).sub (ih.2.mul im) using 1
      simp [beatZero]
    · simp only [pow_succ,Complex.mul_im]
      convert (ih.1.mul im).add (ih.2.mul re) using 1
      simp [beatZero]
      ring

def rotorFlow (i j : CubicSite) (n : ℕ) (s : ℝ) :=
  -(rad s i * rad s j / 361) * ((beat i j s)^n).im / S

theorem rotorRate (i j : CubicSite) (hi : i ≠ 0) (hj : j ≠ 0) (n : ℕ) :
    HasDerivAt (rotorFlow i j n) (n * (localScale*(dclock j-dclock i))) 0 := by
  have dr (l : CubicSite) : HasDerivAt (fun s => rad s l) (-c19SliceKernel l) 0 := by
    simpa [rad,radius] using! (((hasDerivAt_id' (0:ℝ)).mul_const (c19SliceKernel l)).const_sub χref)
  convert (((((dr i).mul (dr j)).div_const 361).neg).mul
    (beatRate i j hi hj n).2).div_const S using 1
  · rfl
  · simp [beatZero,rad,radius,X,localScale,← Ssq]
    field_simp [positiveS.ne']

theorem rotorIncrement (i j : CubicSite) (hi : i ≠ 0) (hj : j ≠ 0) (n : ℕ) :
    HasDerivAt (fun s => rotorFlow i j (n+1) s - rotorFlow i j n s)
      (localScale*(dclock j-dclock i)) 0 := by
  convert (rotorRate i j hi hj (n+1)).sub (rotorRate i j hi hj n) using 1
  push_cast
  ring

end LightDeflection.Matter
