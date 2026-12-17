import LightDeflection.Hits
import LightDeflection.Weights
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

open Stage2

def energy (u v : ℂ) := ‖u‖^2 + ‖v‖^2

/-- Local transverse components, in the pre-arrival principal basis.
The common time-step factor cancels from this kinetic fraction. -/
def measured (t u v : ℂ) (w : ℝ) :=
  ∃ a b c d : ℂ, u = a+c ∧ v = b+d ∧ eig t F a b ∧ eig t slow c d ∧
    star a*c + star b*d = 0 ∧ 0 < energy a b + energy c d ∧
    energy c d / (energy a b + energy c d) = w

theorem scaleMode {t a b : ℂ} {f : ℝ} (h : eig t f a b) (z : ℂ) :
    eig t f (z*a) (z*b) := by
  constructor
  · linear_combination z*h.1
  · linear_combination z*h.2

theorem split {t : ℂ} (m : ‖t‖^2=X*Z) (A B : ℂ) (ha : A ≠ 0) :
    measured t (A*(1-fraction)+B*fraction) (A*(-off t)+B*off t)
      (‖B‖^2*fraction/(‖A‖^2*(1-fraction)+‖B‖^2*fraction)) := by
  obtain ⟨ef,el,h,ortho⟩ := eigenspaces m
  refine ⟨_,_,_,_,rfl,rfl,scaleMode ef A,scaleMode el B,?_,?_⟩
  · rw [star_mul,star_mul]
    linear_combination star A*B*ortho
  · have k : ‖1-(fraction:ℂ)‖^2 = (1-fraction)^2 := by
      rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    have l : ‖(fraction:ℂ)‖^2 = fraction^2 := by rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
    have ex (x : ℂ) : energy (x*(1-fraction)) (x*(-off t)) = ‖x‖^2*(1-fraction) := by
      rw [energy,norm_mul,norm_mul,norm_neg,mul_pow,mul_pow,k,h]
      ring
    have ey (x : ℂ) : energy (x*fraction) (x*off t) = ‖x‖^2*fraction := by
      rw [energy,norm_mul,norm_mul,mul_pow,mul_pow,l,h]
      ring
    rw [ex,ey]
    have a : 0 < fraction := by linarith [fractions.1]
    have b : 0 < 1-fraction := by linarith [fractions.2.1]
    exact ⟨by positivity,rfl⟩

theorem one {t A : ℂ} (m : ‖t‖^2=X*Z) (ha : A ≠ 0) :
    measured t A 0 fraction := by
  convert split m A A ha using 1
  · ring
  · ring
  · rw [show ‖A‖^2*(1-fraction)+‖A‖^2*fraction = ‖A‖^2 by ring]
    field_simp

theorem two {t A : ℂ} (m : ‖t‖^2=X*Z) (ha : A ≠ 0) :
    measured t (A*(1+Z)) (A*(-t)) nextFraction := by
  have hf : 0 < F := by linarith [rootBracket.1]
  have hl := splitSpeeds.1
  have xx : F*(1-fraction)+slow*fraction=1+Z := by
    linarith [weightEq.1,splitSpeeds.2.2.2.1]
  have yy : ((F:ℂ)-slow)*off t=t := by
    have g : (F:ℂ)-slow ≠ 0 := by exact_mod_cast gap.ne'
    unfold off
    push_cast
    field_simp
  have cc : (F:ℂ)*(1-fraction)+slow*fraction=1+Z := by exact_mod_cast xx
  convert split m (A*F) (A*slow) (by exact mul_ne_zero ha (by exact_mod_cast hf.ne')) using 1
  · linear_combination -A*cc
  · linear_combination A*yy
  · rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      mul_pow,mul_pow,sq_abs,sq_abs]
    unfold nextFraction
    rw [mul_assoc,mul_assoc,← mul_add (‖A‖^2)]
    exact (mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha))).symm

def localMix (n : ℕ) (i : CubicSite) :=
  mix ((history 0 n).chi i 2) ((history 0 n).psi i 2)

theorem baseData (n : ℕ) (i : CubicSite) :
    ‖localMix n i‖^2 = X*Z ∧ ‖(history 0 n).psi i 2‖^2/361=Z := by
  obtain ⟨u,v⟩ := environment.self_of_nhds.2 n i
  have x : ‖(history 0 n).chi i 2‖^2/361=X := by simp [u,rad,radius,X]
  have z : ‖(history 0 n).psi i 2‖^2/361=Z := by simp [v,pop,population,radius,K,Z]
  exact ⟨magnitude x z,z⟩

theorem twoReadings (a : Launch) (e : ℝ) (cut : ℤ) :
    let q := run a e cut (history 0)
    (∀ i, depth i = cut+2 → measured (localMix 1 i) ((q 2).chi i 0) ((q 2).psi i 0) fraction) ∧
    (∀ i, depth i = cut+4 → measured (localMix 2 i) ((q 3).chi i 0) ((q 3).psi i 0) nextFraction) := by
  intro q
  have hb := environment.self_of_nhds.1
  constructor
  · intro i hi
    obtain ⟨_,v,u,_⟩ := first a e cut hb i hi
    rw [show (q 2).psi i 0 = 0 from v]
    exact one (baseData 1 i).1 u
  · intro i hi
    obtain ⟨u,v,lit,_⟩ := second a e cut hb i hi
    have eq : (history 0 2).psi (back i) 2 = (history 0 2).psi i 2 := by
      simp [history,bodyHistory,V37WeakSourceBalance.rotatingLayers,population,radius]
    have eZ : star ((history 0 2).psi i 2)*(history 0 2).psi i 2/361 = (Z:ℂ) := by
      rw [conjugate]
      exact_mod_cast (baseData 2 i).2
    rw [show (q 3).chi i 0 = _ from u, show (q 3).psi i 0 = _ from v,eq,eZ,neg_mul,neg_div]
    exact two (baseData 2 i).1 lit

end LightDeflection.Dynamic
