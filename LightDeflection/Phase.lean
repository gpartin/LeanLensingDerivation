import LeanMetric.Rays

/-! Integrate the linearized dispersion equation, then read the slope from the phase. -/
noncomputable section
namespace LightDeflection
open Filter Topology LeanMetric.Rays

def dist (b z : ℝ) := Real.sqrt (b^2+z^2)
def primitive (b z : ℝ) := Real.log (dist b z + z)
def correction (c μ b L z : ℝ) := c*μ*(primitive b z - primitive b (-L))

theorem dist_pos {b : ℝ} (hb : 0 < b) (z : ℝ) : 0 < dist b z := by
  unfold dist
  positivity

theorem dist_sq (b z : ℝ) : dist b z ^ 2 = b^2 + z^2 :=
  Real.sq_sqrt (by positivity)

private theorem log_pos {b : ℝ} (hb : 0 < b) (z : ℝ) : 0 < dist b z + z := by
  nlinarith [dist_pos hb z,dist_sq b z]

theorem along {b : ℝ} (hb : 0 < b) (z : ℝ) :
    HasDerivAt (primitive b) (1 / dist b z) z := by
  have h : HasDerivAt (dist b) (z / dist b z) z := by
    convert (((hasDerivAt_id' z).pow 2).const_add (b^2)).sqrt (show b^2+z^2 ≠ 0 by positivity) using 1
    · rfl
    simp [dist,Pi.pow_apply]
    ring
  have hh := (h.add (hasDerivAt_id' z)).log (log_pos hb z).ne'
  have e : (z / dist b z + 1) / (dist b z + z) = 1 / dist b z := by
    field_simp [(dist_pos hb z).ne',(log_pos hb z).ne']
    ring
  rw [← e]
  exact hh

theorem across {b : ℝ} (hb : 0 < b) (z : ℝ) :
    HasDerivAt (fun y => primitive y z) ((1-z/dist b z)/b) b := by
  have h : HasDerivAt (fun y => dist y z) (b / dist b z) b := by
    convert (((hasDerivAt_id' b).pow 2).add_const (z^2)).sqrt (show b^2+z^2 ≠ 0 by positivity) using 1
    · rfl
    simp [dist,Pi.pow_apply]
    ring
  have hh := (h.add_const z).log (log_pos hb z).ne'
  have e : (b / dist b z) / (dist b z + z) = (1-z/dist b z)/b := by
    field_simp [(dist_pos hb z).ne',(log_pos hb z).ne']
    nlinarith [dist_sq b z]
  rw [e] at hh
  exact hh

theorem gradient (c μ L z : ℝ) {b : ℝ} (hb : 0 < b) :
    HasDerivAt (correction c μ b L) (c*μ/dist b z) z ∧
    HasDerivAt (fun y => correction c μ y L z) (heading c μ b L z) b := by
  constructor
  · rw [show c*μ/dist b z = c*μ*(1/dist b z) by ring]
    exact ((along hb z).sub_const (primitive b (-L))).const_mul (c*μ)
  · have e : heading c μ b L z =
        c*μ*((1-z/dist b z)/b - (1-(-L)/dist b (-L))/b) := by
      simp only [dist,neg_sq,heading]
      ring
    rw [e]
    exact ((across hb z).sub (across hb (-L))).const_mul (c*μ)

theorem uniqueCorrection (c μ L : ℝ) {b : ℝ} (hb : 0 < b) (u : ℝ → ℝ)
    (initial : u (-L) = 0) (du : ∀ z, HasDerivAt u (c*μ/dist b z) z) :
    u = correction c μ b L := by
  have hd (z : ℝ) : HasDerivAt (fun x => u x - correction c μ b L x) 0 z := by
    simpa using! (du z).sub (gradient c μ L z hb).1
  funext z
  have eq := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) z (-L)
  apply sub_eq_zero.mp
  simpa [initial,correction] using eq

def angle (c μ b L s : ℝ) :=
  Real.arctan (s*heading c μ b L L / (1+s*(c*μ/dist b L)))

theorem angleRate (c μ b L : ℝ) :
    HasDerivAt (angle c μ b L) (heading c μ b L L) 0 := by
  have h := ((hasDerivAt_id' (0:ℝ)).mul_const (heading c μ b L L)).div
    (((hasDerivAt_id' (0:ℝ)).mul_const (c*μ/dist b L)).const_add 1) (by simp)
  have d := (Real.hasDerivAt_arctan _).comp (0:ℝ) h
  simpa [angle,Function.comp_def] using! d

theorem distant (c μ b : ℝ) :
    Tendsto (fun L => deriv (angle c μ b L) 0) atTop (𝓝 (-(2*c*μ/b))) := by
  have h := (tendsto_const_nhds (x:= (1:ℝ))).add
    ((tendsto_const_nhds (x:=b)).mul (tendsto_inv_atTop_zero (𝕜:=ℝ)) |>.pow 2)
  have hl : Tendsto (fun L : ℝ => 1 / Real.sqrt (1+(b*L⁻¹)^2)) atTop (𝓝 1) := by
    simpa only [mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero,Real.sqrt_one,div_one] using! (tendsto_const_nhds (x:=(1:ℝ))).div h.sqrt (by simp)
  have hm := hl.const_mul (-(2*c*μ/b))
  rw [mul_one] at hm
  apply hm.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  rw [(angleRate _ _ _ _).deriv,exitHeading]
  have e : 1+(b*L⁻¹)^2 = (b^2+L^2)/L^2 := by field_simp; ring
  rw [e,Real.sqrt_div (by positivity),Real.sqrt_sq hL.le,one_div,inv_div]
end LightDeflection
