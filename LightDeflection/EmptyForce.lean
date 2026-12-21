import LightDeflection.EmptySeed
noncomputable section
namespace LightDeflection.EmptyFar
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000

open LightDeflection.Dynamic.Flyby LightDeflection.Shortcuts
theorem pairFlat {x y : ℝ → ℂ} (a : DifferentiableAt ℝ x 0)
    (b : DifferentiableAt ℝ y 0) (u : x 0 = 0) (v : y 0 = 0) :
    HasDerivAt (fun s => star (x s) * y s) 0 0 := by
  have f : DifferentiableAt ℝ (fun s => star (x s)) 0 := by
    simp only [Complex.star_def]
    fun_prop
  simpa [u,v] using! f.hasDerivAt.mul b.hasDerivAt

/-- At the vacuum reference, a differentiable matter perturbation
can be present. Both factors of the area force vanish at the reference. -/
theorem flatDrive {x : ℝ → Q} (h : regular x) (i : CubicSite)
    (p : ∀ j, (x 0).psi j = c3Zero) (c : density ((x 0).chi i) = 361)
    (a : HasDerivAt (fun s => (x s).chi i 0) 0 0) :
    HasDerivAt (fun s => Carrier.forcing (x s) i) 0 0 := by
  have g := lapSmooth (x:=fun s => W (x s)) (areaSmooth h)
  have gw : lap (W (x 0)) i = c3Zero := by
    funext k
    simp [lap,scalarC19Laplacian,W,p,wedge,c3Zero]
  have z (j k : Fin 3) := pairFlat (h.2 i j) (g i k)
    (show (x 0).psi i j = 0 by rw [p]; rfl)
    (show lap (W (x 0)) i k = 0 by rw [gw]; rfl)
  have t (k : Fin 3) : HasDerivAt (fun s => Complex.normSq ((x s).psi i k)) 0 0 := by
    simpa [p,c3Zero,dotR] using! Modes.squaredResponse (h.2 i k).hasDerivAt
  have dp : HasDerivAt (fun s => density ((x s).psi i)) 0 0 := by
    simpa [density] using! HasDerivAt.fun_sum (u:=Finset.univ) (fun k _ => t k)
  have dc := densitySmooth (x:=fun s => (x s).chi i) (h.1 i)
  have w := (dp.add ((((dc.hasDerivAt.sub_const 361).pow 5).const_mul 3).div_const (19^8))).neg
  have b := w.ofReal_comp.fun_mul a
  have l := (((z 1 0).neg.sub (z 2 1)).const_mul ((2/361:ℝ):ℂ))
  simpa [Carrier.forcing,onC,adj,c,neg_mul,Function.comp_def] using! b.add l

end LightDeflection.EmptyFar
