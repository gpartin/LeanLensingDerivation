import LightDeflection.EmptyWindow
import LightDeflection.MovingBearing
import LightDeflection.FiniteHeading
noncomputable section
namespace LightDeflection.EmptyFar
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000

/-- Actual psi = t times the auxiliary psi, s = t squared. -/
def restoreMatter (t : ℝ) (q : Q) : Q :=
  ⟨fun i => c3ScaleReal t (q.psi i), q.chi⟩

def normalizedStep (s : ℝ) (x q : Q) : Q :=
  let g := lap (W q)
  ⟨fun i k => 2*q.psi i k - x.psi i k + (Wave.tick:ℂ)^2 *
    (((-(density (q.chi i) + s*density (q.psi i)):ℝ):ℂ) * q.psi i k +
      ((-2/361:ℝ):ℂ)*adj (q.chi i) (g i) k),
   fun i k => 2*q.chi i k - x.chi i k + (Wave.tick:ℂ)^2 *
    (((-(s*density (q.psi i) + 3*(density (q.chi i)-361)^5/19^8):ℝ):ℂ) * q.chi i k +
      (((2/361:ℝ):ℂ)*s*adj (q.psi i) (g i) k + (-2:ℂ)*lap q.chi i k))⟩

theorem scaleDensity (t : ℝ) (p : C3) :
    density (c3ScaleReal t p) = t^2*density p := by
  simp [density,c3ScaleReal,map_mul,Complex.normSq_ofReal,pow_two,Finset.mul_sum]

theorem scaleArea (t : ℝ) (q : Q) (i : CubicSite) :
    lap (W (restoreMatter t q)) i = c3ScaleReal t (lap (W q) i) := by
  have u (j : CubicSite) (k : Fin 3) :
      W (restoreMatter t q) j k = (t:ℂ)*W q j k := by
    fin_cases k <;> simp [W,restoreMatter,c3ScaleReal,wedge] <;> ring
  funext k
  simp only [lap,c3ScaleReal,scalarC19Laplacian,u,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  ring

theorem scaleAdj (t : ℝ) (p g : C3) (k : Fin 3) :
    adj p (c3ScaleReal t g) k = (t:ℂ)*adj p g k ∧
    adj (c3ScaleReal t p) (c3ScaleReal t g) k = (t:ℂ)^2*adj p g k := by
  fin_cases k <;> simp [adj,c3ScaleReal] <;> constructor <;> ring

theorem scaledStep (t : ℝ) (x q : Q) :
    advance Wave.tick (restoreMatter t x) (restoreMatter t q) =
      restoreMatter t (normalizedStep (t^2) x q) := by
  have u := scaleArea t q
  simp only [restoreMatter] at u
  simp only [advance,restoreMatter,normalizedStep]
  congr 1 <;> funext i k <;>
    simp only [advanceRow,kickP,kickC,c3Add,u,scaleDensity,c3ScaleReal,adj] <;>
    fin_cases k <;> simp <;> first | ring1 | (left; ring1)

end LightDeflection.EmptyFar
