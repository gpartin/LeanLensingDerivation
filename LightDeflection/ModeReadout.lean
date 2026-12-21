import LightDeflection.BranchWeights
import LightDeflection.SignedPersistence
noncomputable section
namespace LightDeflection.MaxwellReuse
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.PulseSpeed


def rowPick (y : ℝ) (p q u v : ℂ) :=
  score alpha beta (circle (-y)) 1 (ratio y) p q u v

def normalize (y : ℝ) (w : ℂ) := w / (2*Complex.I*(speedWeight y:ℂ))
def readout (y : ℝ) (p q u v : ℂ) := normalize y (rowPick y p q u v)

theorem ratioRows {y : ℝ} (h : D t₀ y = 0) :
    alpha * (circle (-y) * 1) = Modes.A 22 * 1 + Modes.C 22 * ratio y -
      star alpha * (star (circle (-y))*1) ∧
    beta * (circle (-y) * ratio y) = Modes.B 22 * ratio y + Modes.C 22 * 1 -
      star beta * (star (circle (-y))*ratio y) := by
  have t := smallCoeffs.1
  have r : rowA y + mix0*ratio y = 0 := by rw [ratio,mul_div_cancel₀ _ t.ne']; ring
  have s : rowB y*ratio y + mix0 = 0 := by
    change rowA y*rowB y-mix0^2 = 0 at h
    rw [ratio,← mul_div_assoc,← eq_neg_iff_add_eq_zero,div_eq_iff t.ne']
    linear_combination -h
  have l : (rowA y:ℂ) + mix0*(ratio y:ℂ) = 0 := by exact_mod_cast r
  have k : (rowB y:ℂ)*(ratio y:ℂ) + mix0 = 0 := by exact_mod_cast s
  have m := LeanMetric.carrier alpha (-y)
  have n := LeanMetric.carrier beta (-y)
  obtain ⟨_,_,_,_,_,_,a,b⟩ := reference_rotors
  unfold rowA PulseSpeed.a PulseSpeed.A at l
  unfold rowB PulseSpeed.b PulseSpeed.B at k
  unfold Modes.A Modes.B Modes.C diagonalA diagonalB coupling
  unfold mix0 t₀ PulseSpeed.M at l k
  push_cast at l k ⊢
  constructor
  · linear_combination a-m-l
  · linear_combination (ratio y:ℂ)*b-(ratio y:ℂ)*n-k

theorem ownResponse (y : ℝ) (w : ℂ) (h : speedWeight y ≠ 0) :
    let z := circle (-y)
    readout y (star z*w) (star z*(ratio y*w)) w (ratio y*w) = w := by
  intro z
  have p (u : ℂ) : u - star u = 2*Complex.I*u.im := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]; ring
  have a := p (alpha*z)
  have b := p (beta*z)
  rw [star_mul] at a b
  unfold readout normalize rowPick score
  have nz : (2:ℂ)*Complex.I*(speedWeight y:ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr h)
  rw [div_eq_iff nz]
  unfold speedWeight
  push_cast
  change 1*(alpha*z*w-star alpha*(star z*w)) + (ratio y:ℂ)*(beta*z*(ratio y*w) -
    star beta*(star z*(ratio y*w))) = w*(2*Complex.I*((alpha*z).im+(ratio y:ℂ)^2*(beta*z).im))
  linear_combination w*a + w*(ratio y:ℂ)^2*b

theorem rejectOther {y x : ℝ} (hy : D t₀ y = 0) (hx : D t₀ x = 0)
    (ne : circle (-x) ≠ circle (-y)) (w : ℂ) :
    let z := circle (-x)
    readout y (star z*w) (star z*(ratio x*w)) w (ratio x*w) = 0 := by
  intro z
  have a := (ratioRows hx).1
  have b := (ratioRows hx).2
  have s := score_step alpha beta (circle (-y)) 1 (ratio y) (Modes.A 22) (Modes.B 22) (Modes.C 22)
    (star z*w) (star z*(ratio x*w)) w (ratio x*w) (z*w) (z*(ratio x*w))
    (unit_circle _) (ratioRows hy).1 (ratioRows hy).2 (by unfold z; linear_combination w*a)
      (by unfold z; linear_combination w*b)
  have r : rowPick y (star z*w) (star z*(ratio x*w)) w (ratio x*w) = 0 := by
    apply (mul_eq_zero.mp (show (z-circle (-y)) *
      rowPick y (star z*w) (star z*(ratio x*w)) w (ratio x*w) = 0 from ?_)).resolve_left
      (sub_ne_zero.mpr ne)
    unfold rowPick score
    unfold score at s
    have u : star z*z = 1 := unit_circle _
    linear_combination s - (star alpha*w+(ratio y:ℂ)*star beta*(ratio x*w))*u
  rw [readout,r,normalize,zero_div]

theorem normalizedSize (y : ℝ) (w : ℂ) :
    ‖normalize y w‖ = ‖w‖ / (2 * |speedWeight y|) := by
  simp [normalize]

def amplitude (y : ℝ) (q : Trace) (n : ℕ) :=
  normalize y (demod (-y) 1 (ratio y) q n)

theorem initialSize (y : ℝ) (j : CubicSite) (s : ℝ) (n : ℕ) (h : n=0 ∨ n=1) :
    ‖amplitude y (trace j s) n‖ = ‖alpha*circle (-y)-vac‖ / |speedWeight y| := by
  have a : ‖demod (-y) 1 (ratio y) (trace j s) n‖ =
      ‖Modes.signal (-y) 1 (ratio y) (trace j s) 0‖ := by
    rcases h with rfl|rfl
    · simp [demod]
    · exact firstSurvives j s _ _ _
  rw [amplitude,normalizedSize,a,scoreStart,one_mul,norm_mul]
  norm_num
  ring

theorem labNorm (y : ℝ) : ‖alpha*circle (-y)‖ = 1 := by
  have a := norm_unit reference_rotors.1
  rw [Complex.normSq_eq_norm_sq] at a
  rw [norm_mul,circleNorm,mul_one]
  nlinarith [norm_nonneg alpha]

theorem launchOrder {y x : ℝ} (hy : High y) (hx : Low x)
    (j : CubicSite) (s : ℝ) (n : ℕ) (h : n=0 ∨ n=1) :
    10*‖amplitude y (trace j s) n‖ < ‖amplitude x (trace j s) n‖ := by
  have p := largeWeight hy
  obtain ⟨a,b⟩ := smallWeight hx
  have e := visibleNegative (L:=22) (by norm_num) (by norm_num) hx.1 (by linarith [hx.2.1,Real.pi_pos]) hx.2.2
  have t := negativeBranch e (by linarith [hx.2.1,Real.pi_pos]) (neg_neg_of_pos hx.1)
  have d := Complex.abs_im_le_norm (alpha*circle (-x)-vac)
  rw [Complex.sub_im] at d
  have l : 0.24 < ‖alpha*circle (-x)-vac‖ := by
    linarith only [(abs_le.mp d).1,t,phaseBounds.1]
  have g := norm_sub_le (alpha*circle (-y)) vac
  rw [labNorm,circleNorm] at g
  rw [initialSize y j s n h,initialSize x j s n h,
    abs_of_neg (show speedWeight y < 0 by linarith),abs_of_neg b]
  have r : ‖alpha*circle (-y)-vac‖ / -speedWeight y < 1/160 :=
    (div_lt_iff₀ (by linarith)).mpr (by linarith)
  have q : 0.12 < ‖alpha*circle (-x)-vac‖ / -speedWeight x :=
    (lt_div_iff₀ (by linarith)).mpr (by linarith)
  linarith only [r,q]

theorem newSample (y : ℝ) (u : ℂ) :
    ‖readout y 0 0 u 0‖ = ‖u‖/(2*|speedWeight y|) := by
  rw [readout,normalizedSize]
  simp only [rowPick,score,mul_zero,sub_zero,one_mul,add_zero,norm_mul (alpha * circle (-y)) u,labNorm]

theorem entryOrder {y x : ℝ} (hy : High y) (hx : Low x) {u : ℂ} (hu : u ≠ 0) :
    0 < ‖readout y 0 0 u 0‖ ∧ 160 * ‖readout y 0 0 u 0‖ < ‖readout x 0 0 u 0‖ := by
  have a := largeWeight hy
  obtain ⟨b,c⟩ := smallWeight hx
  have d : speedWeight y < 0 := by linarith
  have e := norm_pos_iff.mpr hu
  rw [newSample,newSample,abs_of_neg d,abs_of_neg c]
  have r := mul_pos (show (0:ℝ)<2 by norm_num) (neg_pos.mpr d)
  have t := mul_pos (show (0:ℝ)<2 by norm_num) (neg_pos.mpr c)
  refine ⟨div_pos e r,?_⟩
  rw [← mul_div_assoc,div_lt_div_iff₀ r t]
  linarith only [mul_lt_mul_of_pos_left a e, mul_lt_mul_of_pos_left b e]

end LightDeflection.MaxwellReuse
