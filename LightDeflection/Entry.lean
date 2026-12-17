import LeanMetric.Front
import LightDeflection.Flux
import LeanGravityDerivation.Stage2.PointSource
noncomputable section
namespace LightDeflection
open LeanMetric LeanDirac LeanGauge LeanEinstein Filter Topology
/-- The two existing freely evolving histories cannot be literally identified,
even at a single common site on the weak point family. -/
theorem distinctLaunch {k : Wave.V} (m : Wave.Mode k) (e : ℝ) :
    Stage1.FreelyEvolves Wave.tick (Wave.history m e) ∧
    ∀ᶠ s : ℝ in 𝓝 0, ∀ n i, (Wave.history m e n).psi i ≠ (Stage2.history s n).psi i := by
  refine ⟨Wave.native_wave m e,?_⟩
  filter_upwards [Stage2.point_histories] with s hs
  intro n i he
  have pos := (hs.2 n).1 i
  rw [← he] at pos
  simp [Wave.history,Stage1Native.c3Zero,Stage1Native.density] at pos
variable {S : Type}
/-- At an initially silent receiving site only the incident χ and area
differences enter the first transverse signal. Includes all 18 neighbors. -/
theorem firstArrival (G : C19Lattice S) (h : ℝ) (r p U V u v : S → ℂ) (i : S)
    (hU : U i = 0) (hV : V i = 0) (hu : u i = 0) (hv : v i = 0)
    (clean : ∀ d, area r p u v (G.neighbor i d) = 0) :
    (step h G r p U V u v).chi i 0 = (h:ℂ)^2 * lap G u i ∧
    (step h G r p U V u v).psi i 0 = 0 := by
  have hj : lap G (area r p u v) i = 0 := by
    have he : area r p u v i = 0 := by simp [LeanMetric.area,hu,hv]
    simp [lap,clean,he]
  simp [LeanMetric.step,tangent,fields,hU,hV,hu,hv,hj]
/-- If the next receiving site has exactly one neighbor carrying a
χ-only perturbation, conversion is nonzero on the occupied side.
The background amplitudes here are evaluated at this second step. -/
theorem converted (G : C19Lattice S) {h : ℝ} (hh : h ≠ 0)
    (r p U V u v : S → ℂ) (i : S) (m : C19Neighbor)
    (hV : V i = 0) (hu : u i = 0) (hv : v i = 0)
    (hr : r i ≠ 0) (hp : p (G.neighbor i m) ≠ 0)
    (wave : u (G.neighbor i m) ≠ 0) (pure : v (G.neighbor i m) = 0)
    (other : ∀ d, d ≠ m → area r p u v (G.neighbor i d) = 0) :
    (step h G r p U V u v).psi i 0 ≠ 0 := by
  have hj := one_lap G (area r p u v) i m (by simp [LeanMetric.area,hu,hv]) other
  have w : c19Weight m ≠ 0 := by fin_cases m <;> norm_num [c19Weight]
  have ww := Complex.ofReal_ne_zero.mpr w
  have h' := Complex.ofReal_ne_zero.mpr hh
  simp only [LeanMetric.step,tangent,fields,Matrix.cons_val_zero,hv,hV,hj]
  simp [LeanMetric.area,pure,wave,hp,hr,ww,h']
theorem noPure {r p u f : ℝ} (hr : r ≠ 0) (hp : p ≠ 0) (hu : u ≠ 0) :
    ¬eigen r p u 0 f := by
  intro e
  have h := e.2
  simp [stressP,hr,hp,hu] at h
end LightDeflection
