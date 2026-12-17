import LightDeflection.Split

noncomputable section
namespace LightDeflection.Dynamic

def fraction := (X-slow)/(F-slow)
def nextFraction := slow^2*fraction/(F^2*(1-fraction)+slow^2*fraction)

theorem gap : 0 < F-slow := sub_pos.mpr (splitSpeeds.2.1.trans splitSpeeds.2.2.1)

theorem fractions :
    0.18454 < fraction ∧ fraction < 0.18455 ∧
    0.02818 < nextFraction ∧ nextFraction < 0.02819 ∧
    threshold < nextFraction ∧ threshold < fraction := by
  have h : 0.18454 < fraction ∧ fraction < 0.18455 := by
    unfold fraction
    rw [lt_div_iff₀ gap,div_lt_iff₀ gap]
    unfold X
    constructor <;> linarith only [rootBracket.1,rootBracket.2,Boundary.slowBracket.1,Boundary.slowBracket.2]
  have a : 1.3309465^2 < F^2 := by nlinarith only [rootBracket.1]
  have b : F^2 < 1.3309466^2 := by nlinarith only [rootBracket.1,rootBracket.2]
  have c : 0.476471^2 < slow^2 := by nlinarith only [Boundary.slowBracket.1]
  have d : slow^2 < 0.476472^2 := by nlinarith only [Boundary.slowBracket.1,Boundary.slowBracket.2]
  have times {i j k l : ℝ} (hi : i < j) (hk : k < l) (p : 0 < k) (q : 0 ≤ j) : i*k < j*l :=
    (mul_lt_mul_of_pos_right hi p).trans_le (mul_le_mul_of_nonneg_left hk.le q)
  have y : 0.476471^2 * 0.18454 < slow^2*fraction :=
    times c h.1 (by norm_num) (by linarith)
  have z : slow^2*fraction < 0.476472^2 * 0.18455 :=
    times d h.2 (by linarith [h.1]) (by norm_num)
  have u : 1.3309465^2 * (1-0.18455) < F^2*(1-fraction) :=
    times a (by linarith [h.2]) (by norm_num) (by linarith)
  have v : F^2*(1-fraction) < 1.3309466^2 * (1-0.18454) :=
    times b (by linarith [h.1]) (by linarith [h.2]) (by norm_num)
  have e : 0 < F^2*(1-fraction)+slow^2*fraction := by linarith
  have k : 0.02818 < nextFraction ∧ nextFraction < 0.02819 := by
    unfold nextFraction
    rw [lt_div_iff₀ e,div_lt_iff₀ e]
    constructor <;> linarith
  exact ⟨h.1,h.2,k.1,k.2,by linarith [k.1,crossover.2],by linarith [h.1,crossover.2]⟩

def eig (t : ℂ) (f : ℝ) (u v : ℂ) :=
  (1+(Z:ℂ))*u-star t*v = f*u ∧ (X:ℂ)*v-t*u=f*v
def mix (r p : ℂ) := star r*p/361

theorem conjugate (r : ℂ) : star r*r = (‖r‖:ℂ)^2 := Complex.conj_mul' r

theorem magnitude {r p : ℂ} (x : ‖r‖^2/361=X) (z : ‖p‖^2/361=Z) :
    ‖mix r p‖^2 = X*Z := by
  rw [← x,← z,mix,norm_div,norm_mul,norm_star]
  norm_num
  ring

theorem weightEq :
    (F-slow)*fraction = X-slow ∧
    (F-slow)*(1-fraction) = F-X ∧
    fraction*(1-fraction) = X*Z/(F-slow)^2 := by
  have g := gap.ne'
  obtain ⟨sum,prod⟩ := splitSpeeds.2.2.2
  unfold fraction
  refine ⟨?_,?_,?_⟩ <;> field_simp
  · ring
  · linear_combination X*sum-prod

def off (t : ℂ) := t/((F-slow:ℝ):ℂ)

theorem eigenspaces {t : ℂ} (m : ‖t‖^2 = X*Z) :
    eig t F (1-(fraction:ℂ)) (-off t) ∧ eig t slow (fraction:ℂ) (off t) ∧
    ‖off t‖^2 = fraction*(1-fraction) ∧
    star (1-(fraction:ℂ)) * (fraction:ℂ) + star (-off t)*off t = 0 := by
  have g : (F:ℂ)-slow ≠ 0 := by exact_mod_cast gap.ne'
  have h : (F:ℂ)+slow=1+X+Z := by exact_mod_cast splitSpeeds.2.2.2.1
  have a : ((F:ℂ)-slow)*fraction=(X:ℂ)-slow := by exact_mod_cast weightEq.1
  have b : ((F:ℂ)-slow)*(1-(fraction:ℂ))=(F:ℂ)-X := by exact_mod_cast weightEq.2.1
  have k : ‖off t‖^2 = fraction*(1-fraction) := by
    rw [off,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos gap,div_pow,m,weightEq.2.2]
  have d : star (off t)*off t = (fraction:ℂ)*(1-fraction) := by
    rw [conjugate]
    exact_mod_cast k
  have e : star t * off t = ((F:ℂ)-slow)*fraction*(1-fraction) := by
    have eq : ((F:ℂ)-slow)*off t=t := by unfold off; push_cast; field_simp
    conv_lhs => arg 1; arg 1; rw [← eq]
    rw [star_mul,star_sub,show star (F:ℂ) = (F:ℂ) by simp,show star (slow:ℂ) = (slow:ℂ) by simp]
    rw [mul_comm (star (off t)),mul_assoc,d,mul_assoc]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,k,?_⟩
  · rw [mul_neg,e]
    linear_combination ((fraction:ℂ)-1)*h + (1-(fraction:ℂ))*a
  · unfold off
    push_cast
    field_simp
    linear_combination -t*b
  · rw [e]
    linear_combination -(fraction:ℂ)*h - (fraction:ℂ)*b
  · unfold off
    push_cast
    field_simp
    linear_combination -t*a
  · rw [star_neg,neg_mul,d]
    simp
    ring

end LightDeflection.Dynamic
