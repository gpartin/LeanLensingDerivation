import LightDeflection.Flux
/-! Normal entry in the leading, frozen, transverse model. The bond
variables are χ and the linearized area divided by 19. -/
noncomputable section
namespace LightDeflection.Boundary
open LeanMetric
def wedge (r p u v : ℝ) := (p*u-r*v)/19
theorem bondForm (r p u v : ℝ) :
    stiffness r p u v = u^2 + wedge r p u v ^ 2 := by
  unfold stiffness wedge
  ring
/-- Transform the stiffness into coordinates (u,w). -/
theorem transformed (r p u v : ℝ) :
    let w := wedge r p u v
    stressR r p u v = u + (p/19)*w ∧
    wedge r p (stressR r p u v) (stressP r p u v) =
      (p/19)*u + (r^2/361+p^2/361)*w := by
  unfold stressR stressP wedge
  constructor <;> ring
def mode (x z t f u w : ℝ) :=
  u+t*w=f*u ∧ t*u+(x+z)*w=f*w
theorem liftMode {r p f u w : ℝ} (hr : r ≠ 0)
    (h : mode (r^2/361) (p^2/361) (p/19) f u w) :
    ∃ v, wedge r p u v = w ∧ eigen r p u v f := by
  let v := (p*u-19*w)/r
  have e : wedge r p u v = w := by unfold wedge v; field_simp; ring
  obtain ⟨a,b⟩ := transformed r p u v
  rw [e,h.1] at a
  rw [a,e,h.2] at b
  refine ⟨v,e,a,?_⟩
  unfold wedge at b e
  apply mul_left_cancel₀ hr
  linear_combination -19*b + 19*f*e
/-- Orthogonal decomposition of incident (χ,area/19) = (1,0). -/
def high (f l : ℝ) := (1-l)/(f-l)
def low (f l : ℝ) := (f-1)/(f-l)
def side (t f l : ℝ) := t/(f-l)
theorem project {f l x z t : ℝ} (gap : l < f) (sum : f+l = 1+x+z)
    (prod : f*l=x) (ht : t^2=z) :
    let a := high f l
    let b := low f l
    let d := side t f l
    a+b=1 ∧ a*b=d^2 ∧ a^2+d^2=a ∧ b^2+(-d)^2=b ∧
    mode x z t f a d ∧ mode x z t l b (-d) := by
  have nz := (sub_pos.mpr gap).ne'
  have e : (1-l)*(f-1)=t^2 := by linarith
  have ab : high f l + low f l = 1 := by unfold high low; field_simp; ring
  have ad : high f l * low f l = side t f l ^ 2 := by
    unfold high low side
    field_simp
    linarith
  refine ⟨ab,ad,?_,?_,?_,?_⟩
  · nlinarith [congrArg (fun y => high f l * y) ab]
  · nlinarith [congrArg (fun y => low f l * y) ab]
  · unfold mode high side
    constructor <;> field_simp
    · linarith
    · linear_combination -t*sum
  · unfold mode low side
    constructor <;> field_simp
    · linarith
    · linear_combination t*sum
/-- For an eigenvector the bond norm is the stiffness. -/
theorem normIdentity {r p u v f : ℝ} (e : eigen r p u v f) :
    u^2+wedge r p u v^2 = f*(u^2+v^2) := by
  rw [← bondForm]
  obtain ⟨a,b⟩ := e
  unfold stressR at a
  unfold stressP at b
  unfold stiffness
  linear_combination u*a + v*b
/-- The normal flux of the transmitted mode at unit frequency. -/
theorem power {r p u v c : ℝ} (e : eigen r p u v (c^2)) (amp : ℝ) :
    flux r p (amp*u) (amp*v) 1 (1/c) =
      (amp^2/c)*(u^2+wedge r p u v^2) := by
  have h : eigen r p (amp*u) (amp*v) (c^2) := by
    obtain ⟨a,b⟩ := e
    unfold stressR at a
    unfold stressP at b
    unfold eigen stressR stressP
    constructor
    · linear_combination amp*a
    · linear_combination amp*b
  rw [modeFlux h,normIdentity e]
  ring
def reflected (c : ℝ) := (c-1)/(c+1)
def transmitted (c : ℝ) := 2*c/(c+1)
def through (c : ℝ) := 4*c/(c+1)^2
/-- Continuity of the bond coordinate and its normal derivative,
with no surface source and no wave incoming from the occupied side. -/
theorem solve {c R T : ℝ} (hc : 0 < c) :
    (1+R=T ∧ 1-R=T/c) ↔ (R=reflected c ∧ T=transmitted c) := by
  unfold reflected transmitted
  constructor
  · rintro ⟨a,b⟩
    have h := (eq_div_iff hc.ne').mp b
    have ac := congrArg (fun t => t*c) a
    constructor <;> rw [eq_div_iff (by positivity : c+1 ≠ 0)] <;> linarith
  · rintro ⟨rfl,rfl⟩
    constructor <;> field_simp <;> ring
theorem balance {c : ℝ} (hc : 0 < c) :
    transmitted c ^ 2 / c = through c ∧ reflected c ^ 2 + through c = 1 := by
  unfold transmitted reflected through
  constructor <;> field_simp <;> ring
open Filter Topology

/-- A leading interface rule from two successive bond differences.
A bounded acceleration multiplied by a vanishing mesh cannot sustain a
finite slope jump. A finite first difference cannot sustain a value jump. -/
theorem matchingLimit {c R T : ℝ} (hc : 0 < c)
    (dx left right front back load : ℕ → ℝ)
    (mesh : Tendsto dx atTop (𝓝 0))
    (inTrace : Tendsto left atTop (𝓝 (1+R)))
    (outTrace : Tendsto right atTop (𝓝 T))
    (inSlope : Tendsto back atTop (𝓝 (1-R)))
    (outSlope : Tendsto front atTop (𝓝 (T/c)))
    (bond : ∀ n, right n - left n = dx n * front n)
    (row : ∀ n, front n - back n = dx n * load n)
    (regular : Tendsto (fun n => dx n * load n) atTop (𝓝 0)) :
    R = reflected c ∧ T = transmitted c := by
  have a := mesh.mul outSlope
  rw [zero_mul] at a
  have q : Tendsto (fun n => right n - left n) atTop (𝓝 0) :=
    a.congr' (Eventually.of_forall fun n => (bond n).symm)
  have r : Tendsto (fun n => front n - back n) atTop (𝓝 0) :=
    regular.congr' (Eventually.of_forall fun n => (row n).symm)
  exact (solve hc).mp ⟨(sub_eq_zero.mp (tendsto_nhds_unique (outTrace.sub inTrace) q)).symm,
    (sub_eq_zero.mp (tendsto_nhds_unique (outSlope.sub inSlope) r)).symm⟩

end LightDeflection.Boundary
