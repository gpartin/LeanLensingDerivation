import LeanMetric.Interval
import LeanMaxwellDerivation.Transport

/-! Two checks of direction, with distinct inputs. No equality of the two modes is assumed. -/
noncomputable section
namespace LightDeflection
open LeanMetric LeanMetric.Interval LeanMetric.Regulation

/-- The measured flux of the Maxwell vacuum mode has no component
perpendicular to its wave vector. A dark detector gives a zero cross product too. -/
theorem vacuumFlux {k : LeanEinstein.Wave.V} (m : LeanEinstein.Wave.Mode k)
    (θ : ℝ) (i j : Fin 3) :
    LeanEinstein.Wave.poynting m θ i * k j =
      LeanEinstein.Wave.poynting m θ j * k i := by
  simp only [LeanEinstein.Wave.flux_momentum, LeanEinstein.Wave.scale,
    LeanEinstein.Wave.momentum_formula]
  ring

/-- The two component stresses are derivatives of the quadratic bond energy. -/
def stressR (r p u v : ℝ) := (1+p^2/361)*u - p*r/361*v
def stressP (r p u v : ℝ) := (r^2/361)*v - p*r/361*u

theorem work (r p u v a b : ℝ) :
    stiffness r p (u+a) (v+b) - stiffness r p u v - stiffness r p a b =
      2*(stressR r p u v*a + stressP r p u v*b) := by
  unfold stiffness stressR stressP
  ring

def eigen (r p u v f : ℝ) :=
  stressR r p u v = f*u ∧ stressP r p u v = f*v

theorem occupiedMode {r p : ℝ} (hr : r ≠ 0) (hp : p ≠ 0) :
    let f := fast (r^2/361) (p^2/361)
    ∃ u v, u ≠ 0 ∧ v ≠ 0 ∧ eigen r p u v f := by
  intro f
  obtain ⟨_,hlt,_,_⟩ := local_metric (show 0 < r^2/361 by positivity)
    (show 0 < p^2/361 by positivity)
  have h := (fast_law (x:=r^2/361) (show 0 < p^2/361 by positivity)).2
  change shell _ _ f = 0 at h
  have hne : f - r^2/361 ≠ 0 := by
    intro he
    have e := sub_eq_zero.mp he
    unfold shell at h
    rw [e] at h
    have pos : 0 < p^2/361 * (r^2/361) := by positivity
    linarith
  refine ⟨f-r^2/361, -(p*r/361), hne, by exact neg_ne_zero.mpr (by positivity), ?_⟩
  unfold eigen stressR stressP
  unfold shell at h
  constructor
  · linear_combination -h
  · ring

/-- Local principal energy flux in one spatial coordinate, using
temporal derivatives −ω(u,v) and spatial derivatives k(u,v). -/
def flux (r p u v ω k : ℝ) :=
  -((-ω*u)*stressR r p (k*u) (k*v) + (-ω*v)*stressP r p (k*u) (k*v))

theorem modeFlux {r p u v f : ℝ} (mode : eigen r p u v f) (ω k : ℝ) :
    flux r p u v ω k = ω*f*(u^2+v^2)*k := by
  unfold flux
  obtain ⟨a,b⟩ := mode
  unfold stressR stressP at *
  linear_combination ω*u*k*a + ω*v*k*b

theorem fluxSlope {r p u v f ω k : ℝ} (mode : eigen r p u v f)
    (hu : u ≠ 0) (hf : 0 < f) (hw : 0 < ω) (hk : 0 < k) (q : ℝ) :
    0 < flux r p u v ω k ∧ flux r p u v ω q / flux r p u v ω k = q / k := by
  rw [modeFlux mode,modeFlux mode]
  have h : 0 < u^2+v^2 := by positivity
  constructor
  · positivity
  · field_simp

end LightDeflection
