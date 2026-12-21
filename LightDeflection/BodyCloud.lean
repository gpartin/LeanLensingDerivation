import LightDeflection.MassCalibration
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

/-- The extra term that a purely longitudinal cloud would have to suppress.
No stationarity, linearization or choice of real phases is used. -/
theorem cloudKick (x y : Q) (i : CubicSite)
    (prev : x.chi i 0 = 0) (axis : ∀ j, y.chi j 0 = 0 ∧ y.chi j 1 = 0) :
    (advance (1/19) x y).chi i 0 =
      -(2/361^2:ℂ) * star (y.psi i 2) * lap (W y) i 1 := by
  have a : lap y.chi i 0 = 0 := by
    simp [lap,scalarC19Laplacian,fun j => (axis j).1]
  have b : lap (W y) i 0 = 0 := by
    simp [lap,scalarC19Laplacian,W,wedge,fun j => (axis j).1,fun j => (axis j).2]
  simp [advance,advanceRow,kickC,c3Add,c3ScaleReal,adj,prev,(axis i).1,a,b]
  ring

theorem cloudKickOther (x y : Q) (i : CubicSite)
    (prev : x.chi i 1 = 0) (axis : ∀ j, y.chi j 0 = 0 ∧ y.chi j 1 = 0) :
    (advance (1/19) x y).chi i 1 =
      -(2/361^2:ℂ) * star (y.psi i 2) * lap (W y) i 2 := by
  have a : lap y.chi i 1 = 0 := by
    simp [lap,scalarC19Laplacian,fun j => (axis j).2]
  have b : lap (W y) i 0 = 0 := by
    simp [lap,scalarC19Laplacian,W,wedge,fun j => (axis j).1,fun j => (axis j).2]
  simp [advance,advanceRow,kickC,c3Add,c3ScaleReal,adj,prev,(axis i).2,a,b]
  ring

end LightDeflection.Matter
