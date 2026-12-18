import LightDeflection.FlightScale
noncomputable section
namespace LightDeflection.Dynamic.Flyby
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

open Stage2
open scoped LeanEinstein.Stage2

def rotor := V2.harmonicPhaseStep (1/19) K

theorem rotorUnit : Complex.normSq rotor = 1 :=
  (V2.harmonic_phase_step_laws _ _ background_interior.2.2.1.le).1

private theorem phaseSquare {x : ℂ} (h : Complex.normSq x = 1) :
    (x^2).re = 2*x.re^2 - 1 := by
  rw [pow_two,Complex.mul_re]
  rw [Complex.normSq_apply] at h
  linarith

theorem quarter : (rotor^4).re < 0 ∧ (rotor^4).im ≠ 0 := by
  have h : 0.923 < rotor.re ∧ rotor.re < 0.9235 := by
    change 0.923 < 1 - (1/19:ℝ)^2*K/2 ∧ 1 - (1/19:ℝ)^2*K/2 < 0.9235
    norm_num [K,bath,Stage2.slope,w]
  have y : 0.70 < (rotor^2).re ∧ (rotor^2).re < 0.706 := by
    rw [phaseSquare rotorUnit]
    constructor <;> nlinarith [h.1,h.2]
  have unit (n : ℕ) : Complex.normSq (rotor^n) = 1 := by simp [map_pow,rotorUnit]
  rw [show 4 = 2*2 by rfl,pow_mul]
  constructor
  · rw [phaseSquare (unit 2)]
    nlinarith [y.1,y.2]
  · have t := unit 2
    rw [Complex.normSq_apply] at t
    have nz : (rotor^2).im ≠ 0 := by
      intro z
      rw [z] at t
      nlinarith [y.1,y.2]
    have p : 0 < (rotor^2).re := by linarith [y.1]
    rw [sq (rotor^2),Complex.mul_im,mul_comm,← two_mul]
    exact mul_ne_zero (by norm_num) (mul_ne_zero nz p.ne')

private theorem mixedSigns (x y : ℂ) (u : Complex.normSq x = 1) (v : Complex.normSq y = 1)
    (r : y.re < 0) (p : y.im ≠ 0) :
    (x.re < 0 ∨ (x*y).re < 0 ∨ (x*y*y).re < 0) ∧
    (0 < x.re ∨ 0 < (x*y).re ∨ 0 < (x*y*y).re) := by
  rw [Complex.normSq_apply] at u v
  have eq : (x*y*y).re + x.re = 2*y.re*(x*y).re := by
    simp only [Complex.mul_re,Complex.mul_im]
    linear_combination -x.re * v
  have no : x.re ≠ 0 ∨ (x*y).re ≠ 0 := by
    by_contra! bad
    obtain ⟨a,b⟩ := bad
    rw [Complex.mul_re,a,zero_mul,zero_sub,neg_eq_zero] at b
    rw [a,(mul_eq_zero.mp b).resolve_right p] at u
    norm_num at u
  constructor
  · by_contra! bad
    have z := mul_nonpos_of_nonpos_of_nonneg r.le bad.2.1
    rcases no with n|n
    · exact n (by linarith [bad.1,bad.2.2])
    · have := mul_neg_of_neg_of_pos r (lt_of_le_of_ne bad.2.1 (Ne.symm n))
      linarith [bad.1,bad.2.2]
  · by_contra! bad
    have z := mul_nonneg_of_nonpos_of_nonpos r.le bad.2.1
    rcases no with n|n
    · exact n (by linarith [bad.1,bad.2.2])
    · have := mul_pos_of_neg_of_neg r (lt_of_le_of_ne bad.2.1 n)
      linarith [bad.1,bad.2.2]

theorem clockSigns (n : ℕ) :
    ((rotor^n).re < 0 ∨ (rotor^(n+4)).re < 0 ∨ (rotor^(n+8)).re < 0) ∧
    (0 < (rotor^n).re ∨ 0 < (rotor^(n+4)).re ∨ 0 < (rotor^(n+8)).re) := by
  rw [show n+8 = n+4+4 by omega,pow_add rotor (n+4),pow_add rotor n]
  exact mixedSigns _ _ (by simp [map_pow,rotorUnit]) (by simp [map_pow,rotorUnit]) quarter.1 quarter.2

end LightDeflection.Dynamic.Flyby
