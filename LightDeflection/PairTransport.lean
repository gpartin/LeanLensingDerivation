import LightDeflection.ModalFlux
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Two carrier waves at a common spatial frequency, at one middle time. -/
def combined (z w k u v : ℂ) :=
  Carrier.flux (star z*u + star w*v) (u+v) (z*u+w*v)
    (k*(star z*u + star w*v)) (k*(u+v)) (k*(z*u+w*v))

theorem interference (z w k u v : ℂ) (hk : Complex.normSq k = 1) :
    combined z w k u v = harmonic z k u + harmonic w k v +
      2*(z.im+w.im)*k.im*dotR u v := by
  rw [combined,Carrier.flux,map_mul,map_mul,hk,harmonicFlux,harmonicFlux]
  simp [dotR, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

def beats (z w u v : ℂ) (N : ℕ) :=
  ((∑ n ∈ Finset.range N, (z * star w)^n) * (u * star v)).re

def transported (z w k u v : ℂ) (N : ℕ) :=
  ∑ n ∈ Finset.range N, combined z w k (z^n*u) (w^n*v)

theorem exactTransport {z w k : ℂ} (hz : Complex.normSq z = 1)
    (hw : Complex.normSq w = 1) (hk : Complex.normSq k = 1) (u v : ℂ) (N : ℕ) :
    transported z w k u v N =
      N * (harmonic z k u + harmonic w k v) + 2*(z.im+w.im)*k.im*beats z w u v N := by
  have step (n : ℕ) : dotR (z^n*u) (w^n*v) = ((z * star w)^n * (u * star v)).re := by
    unfold dotR
    rw [star_mul, star_pow, mul_pow]
    congr 1
    ring
  unfold transported beats
  simp only [interference _ _ _ _ _ hk, harmonicFlux, map_mul, map_pow, hz, hw, one_pow,
    one_mul, step, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Finset.sum_mul, Complex.re_sum, Finset.mul_sum]
  ring

theorem boundedBeats {z w : ℂ} (hz : unit z) (hw : unit w) (ne : z ≠ w)
    (u v : ℂ) (N : ℕ) :
    |beats z w u v N| ≤ 2 / ‖z * star w - 1‖ * ‖u * star v‖ := by
  let q := z * star w
  have nq : q - 1 ≠ 0 := by
    intro h
    apply ne
    calc
      z = q*w := by rw [show q = z * star w from rfl, mul_assoc, show star w*w = 1 from hw,mul_one]
      _ = w := by rw [sub_eq_zero.mp h,one_mul]
  have hq : ‖q‖ = 1 := by
    have e : Complex.normSq q = 1 := by simp [q,map_mul,norm_unit hz,norm_unit hw]
    rw [Complex.normSq_eq_norm_sq] at e
    nlinarith [norm_nonneg q]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (le_div_iff₀ (norm_pos_iff.mpr nq)).mpr
  rw [← norm_mul,geom_sum_mul]
  exact (norm_sub_le _ _).trans (by rw [norm_pow,hq,one_pow,norm_one]; norm_num)

theorem rotorUnit (x : ℝ) : unit (alpha*circle x) := by
  unfold unit
  rw [star_mul,mul_assoc,← mul_assoc (star alpha),show star alpha*alpha=1 from reference_rotors.1,
    one_mul]
  exact unit_circle x

theorem rotorNe {x y : ℝ} (l : -Real.pi < x) (lt : x < y) (r : y < Real.pi) :
    alpha*circle x ≠ alpha*circle y := by
  have ha : alpha ≠ 0 := by
    intro h
    have e := norm_unit reference_rotors.1
    simp [h] at e
  exact fun h => distinct l lt r (mul_left_cancel₀ ha h)

/-- Each fixed nondegenerate pair eventually has strictly positive cumulative
current. The onset depends on both amplitudes and the mode separation. -/
theorem jointForward {x y : ℝ} (hx : seen 22 x) (hy : seen 22 y)
    (l : -Real.pi < x) (lt : x < y) (r : y < 0)
    {d : ℤ} (lo : 1 ≤ d) (hi : d ≤ 2) {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∀ᶠ N : ℕ in atTop,
      0 < transported (alpha*circle x) (alpha*circle y) (circle (-(d:ℝ)*(Real.pi/3))) u v N := by
  let z := alpha*circle x
  let w := alpha*circle y
  let k := circle (-(d:ℝ)*(Real.pi/3))
  let P := harmonic z k u + harmonic w k v
  have hp : 0 < P := add_pos
    ((oriented x lo hi hu).1.mpr (negativeBranch hx l (lt.trans r)))
    ((oriented y lo hi hv).1.mpr (negativeBranch hy (l.trans lt) r))
  let C := 2*(z.im+w.im)*k.im
  let B := |C| * (2 / ‖z * star w - 1‖ * ‖u * star v‖)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop (B/P))]
    with N hn
  have bound : |C*beats z w u v N| ≤ B := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (boundedBeats (rotorUnit x) (rotorUnit y)
      (rotorNe l lt (r.trans Real.pi_pos)) u v N) (abs_nonneg _)
  rw [exactTransport (norm_unit (rotorUnit x)) (norm_unit (rotorUnit y))
    (norm_unit (unit_circle _))]
  change 0 < (N:ℝ)*P + C*beats z w u v N
  linarith only [(abs_le.mp bound).1, (div_lt_iff₀ hp).mp hn]

end LightDeflection.Dynamic.Flyby.Modes
