import LightDeflection.MassCalibration
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

def spin : ℂ := ↑C + ↑S * Complex.I
def spinRate : ℂ := ↑(H*g/χref) + ↑(-C*(H*g)/S/χref) * Complex.I

theorem spinZero (i : CubicSite) : tuned i 0 = spin := by
  apply Complex.ext <;> simp [spin,tuned,turnZero,pitchZero]

theorem spinSlope {i : CubicSite} (hi : i ≠ 0) :
    HasDerivAt (tuned i) (spinRate * ↑(c19SliceKernel i)) 0 := by
  convert (turnSlope i hi).ofReal_comp.add
    ((pitchSlope i hi).ofReal_comp.mul_const Complex.I) using 1
  · funext s
    apply Complex.ext <;> simp [tuned]
  · unfold spinRate dclock
    push_cast
    ring

/-- Coefficient of the transverse amplitude in the candidate wedge. -/
def sheet (n : ℕ) (s : ℝ) (i : CubicSite) :=
  -LeanMetric.alpha^n * (rad s i:ℂ) * (tuned i s)^n

def sheetRate (n : ℕ) := -LeanMetric.alpha^n *
  (-spin^n + ↑χref * ((n:ℂ)*spin^(n-1)*spinRate))

theorem sheetSlope (n : ℕ) {i : CubicSite} (hi : i ≠ 0) :
    HasDerivAt (fun s => sheet n s i) (sheetRate n * ↑(c19SliceKernel i)) 0 := by
  have dr : HasDerivAt (fun s => rad s i) (-c19SliceKernel i) 0 := by
    simpa [rad,radius] using! (((hasDerivAt_id' (0:ℝ)).mul_const (c19SliceKernel i)).const_sub χref)
  convert (dr.ofReal_comp.const_mul (-LeanMetric.alpha^n)).mul ((spinSlope hi).pow n) using 1
  · rfl
  · simp [spinZero,sheetRate,rad,radius]
    ring

def sheetLap (i : CubicSite) (n : ℕ) (s : ℝ) :=
  scalarC19Laplacian infiniteGeometry (sheet n s) i

theorem sheetFlat (i : CubicSite) (n : ℕ) : sheetLap i n 0 = 0 := by
  simp [sheetLap,scalarC19Laplacian,sheet,spinZero,rad,radius]

theorem sheetHarmonic (n : ℕ) {i : CubicSite} (hi : i ≠ 0) (away : ∀ d, nb i d ≠ 0) :
    HasDerivAt (sheetLap i n) 0 0 := by
  have z := harmonic 1 hi
  let V := fun d => (c19Weight d:ℂ) *
    (sheetRate n * ↑(c19SliceKernel i) - sheetRate n * ↑(c19SliceKernel (nb i d)))
  have sum : ∑ d, V d = 0 := by
    rw [← mul_zero (-sheetRate n),← z,scalarC19Laplacian,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    simp [V,nb,rad,radius]
    ring
  have t (d : C19Neighbor) (_ : d ∈ Finset.univ) :
      HasDerivAt (fun s => (c19Weight d:ℂ)*(sheet n s i - sheet n s (nb i d))) (V d) 0 :=
    ((sheetSlope n hi).sub (sheetSlope n (away d))).const_mul _
  rw [← sum]
  exact HasDerivAt.fun_sum t

end LightDeflection.Matter
