import LightDeflection.ForwardControl
import LightDeflection.PulsePowerCheck
noncomputable section
namespace LightDeflection.PulseComparison
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic hiding ratio
open LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes hiding A B
open LightDeflection.PulseSpeed
open LightDeflection.MaxwellReuse

/-- Spatial slope of the symmetric two-field operator on the χ-normalized eigenvector. -/
def stiffness (y : ℝ) := PulseSpeed.A - 2*PulseSpeed.M*ratio y + PulseSpeed.B*(ratio y)^2

theorem stiffnessForm (y : ℝ) :
    stiffness y = 1 + (pop0-radius0*ratio y)^2/361 := by
  unfold stiffness PulseSpeed.A PulseSpeed.B PulseSpeed.M m11 m22 LeanMetric.mix
  ring

theorem stiff (y : ℝ) : 1 ≤ stiffness y := by
  rw [stiffnessForm]; exact le_add_of_nonneg_right (by positivity)

theorem rowIdentities {y : ℝ} (h : D t₀ y = 0) :
    rowB y ≠ 0 ∧ mix0 = -ratio y * rowB y ∧ rowA y = ratio y ^ 2 * rowB y := by
  have e : rowA y * rowB y - mix0^2 = 0 := h
  have m := smallCoeffs.1
  have g : mix0 = -ratio y * rowB y := by
    rw [ratio, neg_div, neg_neg,div_mul_eq_mul_div,eq_div_iff m.ne']
    linear_combination -e
  refine ⟨fun z => m.ne' (by rw [g,z,mul_zero]),g,?_⟩
  have f : rowA y = -ratio y*mix0 := by rw [ratio,neg_div,neg_neg,div_mul_cancel₀ _ m.ne']
  linear_combination f - ratio y*g

def plusRoot (y : ℝ) := (P y + Real.sqrt (disc y))/(2*PulseSpeed.B)
def cosLow (y : ℝ) := Real.sqrt (9 - plusRoot y/dt^2/8) - 2
def lowPitch (y : ℝ) := Real.arccos (cosLow y)

theorem plusBase {y : ℝ} (h : Low y) : 0 < disc y ∧ plusRoot y = t₀ := by
  obtain ⟨_,m,g⟩ := rowIdentities h.2.2
  have n : rowB y < 0 := neg_of_mul_pos_right (m ▸ smallCoeffs.1) (neg_nonpos.mpr (lowRatio h).1.le)
  have id : P y - 2*PulseSpeed.B*t₀ = rowB y * stiffness y := by
    have c := coeff.1
    change a y - t₀*PulseSpeed.A = _ at g
    unfold P stiffness
    change t₀*PulseSpeed.M = _ at m
    have b : b y = rowB y + t₀*PulseSpeed.B := by unfold rowB; ring
    linear_combination PulseSpeed.B*g + PulseSpeed.A*b + 2*PulseSpeed.M*m + 2*t₀*c
  have r : P y - 2*PulseSpeed.B*t₀ < 0 := id.trans_lt (mul_neg_of_neg_of_pos n (by linarith [stiff y]))
  have d := h.2.2
  rw [quad] at d
  have v : disc y = (P y - 2*PulseSpeed.B*t₀)^2 := by
    unfold disc
    linear_combination -4*PulseSpeed.B*d
  refine ⟨v.symm ▸ sq_pos_of_neg r,?_⟩
  rw [plusRoot,v,Real.sqrt_sq_eq_abs,abs_of_neg r]
  have bp := coeff.2.1
  field_simp
  ring

theorem lowLaw {y : ℝ} (h : Low y) :
    lowPitch y = Real.pi/3 ∧ DifferentiableAt ℝ lowPitch y ∧
    ∀ᶠ x in 𝓝 y, shell (symbol (lowPitch x)) (-x) := by
  obtain ⟨g,f⟩ := plusBase h
  have t : 9 - plusRoot y/dt^2/8 = (5/2:ℝ)^2 := by rw [f]; norm_num [t₀,dt]
  have u : cosLow y = 1/2 := by rw [cosLow,t,Real.sqrt_sq (by norm_num)]; norm_num
  have F : DifferentiableAt ℝ plusRoot y := by
    have d : DifferentiableAt ℝ disc y := by unfold disc P a b LeanMetric.shift; fun_prop
    have p : DifferentiableAt ℝ P y := by unfold P a b LeanMetric.shift; fun_prop
    exact (p.add (d.sqrt g.ne')).div_const _
  have C : DifferentiableAt ℝ cosLow y :=
    ((((F.div_const _).div_const _).const_sub 9).sqrt (by rw [t]; norm_num)).sub_const _
  have k : lowPitch y = Real.pi/3 := by
    rw [lowPitch,u,← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  refine ⟨k,(Real.differentiableAt_arccos.mpr (by rw [u]; norm_num)).comp y C,?_⟩
  have d : Continuous disc := by unfold disc P a b LeanMetric.shift; fun_prop
  filter_upwards [d.continuousAt.eventually (lt_mem_nhds g),
    C.continuousAt.eventually (Ioo_mem_nhds (show -1 < cosLow y by linarith)
      (show cosLow y < 1 by linarith)),
    F.continuousAt.eventually (gt_mem_nhds (show plusRoot y < 72*dt^2 by rw [f]; norm_num [t₀,dt]))]
    with x dg cx fx
  have sq := Real.sq_sqrt (show 0 ≤ 9 - plusRoot x/dt^2/8 by
    norm_num [dt,div_eq_mul_inv] at fx ⊢; linarith only [fx])
  have p : dt^2*symbol (lowPitch x) = plusRoot x := by
    rw [diagonal,Real.cos_two_mul,lowPitch,Real.cos_arccos cx.1.le cx.2.le]
    unfold cosLow dt
    unfold dt at sq
    linear_combination -8/361*sq
  change D (dt^2*symbol (lowPitch x)) x = 0
  rw [p,quad,plusRoot]
  have l := coeff.2.1
  have w := Real.sq_sqrt (show 0 ≤ disc x from le_of_lt dg)
  field_simp
  unfold disc at w ⊢
  linear_combination w


end LightDeflection.PulseComparison
