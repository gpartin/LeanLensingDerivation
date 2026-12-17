import LightDeflection.Lens

noncomputable section
namespace LightDeflection.Boundary
open LeanEinstein

def pulse (g : ℝ → ℝ) (a k t z : ℝ) := a*g (t-k*z)

/-- The normal trace of the oscillatory real Maxwell carrier, with
unit frequency and wave speed in incident coordinates. -/
def incident {k : Wave.V} (m : Wave.Mode k) (i : Fin 3) (t : ℝ) :=
  m.u i*Real.cos t - m.v i*Real.sin t

theorem maxwellTrace {k : Wave.V} (m : Wave.Mode k) (i : Fin 3) (t z : ℝ) :
    (Wave.carrier m (z-t) i).re - m.bias i = pulse (incident m i) 1 1 t z := by
  simp only [Wave.carrier,Wave.profile,pulse,incident,one_mul]
  rw [show z-t = -(t-z) by ring,Real.cos_neg,Real.sin_neg]
  ring

theorem incidentDerivatives {k : Wave.V} (m : Wave.Mode k) (i : Fin 3) (t : ℝ) :
    HasDerivAt (incident m i) (-m.u i*Real.sin t - m.v i*Real.cos t) t ∧
    HasDerivAt (fun x => -m.u i*Real.sin x - m.v i*Real.cos x) (-incident m i t) t := by
  constructor
  · rw [show -m.u i*Real.sin t = m.u i * (-Real.sin t) by ring]
    exact ((Real.hasDerivAt_cos t).const_mul _).sub ((Real.hasDerivAt_sin t).const_mul _)
  · rw [show -incident m i t = -m.u i * Real.cos t - m.v i * (-Real.sin t) by
      unfold incident; ring]
    exact ((Real.hasDerivAt_sin t).const_mul _).sub ((Real.hasDerivAt_cos t).const_mul _)

variable {g v acc : ℝ → ℝ}

theorem spatialD (h : ∀ t, HasDerivAt g (v t) t) (a k t z : ℝ) :
    HasDerivAt (pulse g a k t) (a*(-k)*v (t-k*z)) z := by
  have arg := ((hasDerivAt_id' z).const_mul k).const_sub t
  have e := ((h (t-k*z)).comp z arg).const_mul a
  rw [mul_one] at e
  rw [show a*(-k)*v (t-k*z) = a*(v (t-k*z)* -k) by ring]
  exact e

theorem timeD (h : ∀ t, HasDerivAt g (v t) t) (a k t z : ℝ) :
    HasDerivAt (fun s => pulse g a k s z) (a*v (t-k*z)) t := by
  have e := ((h (t-k*z)).comp t ((hasDerivAt_id' t).sub_const (k*z))).const_mul a
  rw [mul_one] at e
  exact e

/-- Each pulse satisfies the projected principal wave equation at every
point of its half-space. k is signed inverse speed. -/
theorem travels (h : ∀ t, HasDerivAt g (v t) t)
    (hv : ∀ t, HasDerivAt v (acc t) t) {c k : ℝ} (hk : c^2*k^2=1) (a t z : ℝ) :
    deriv (fun s => deriv (fun r => pulse g a k r z) s) t =
      c^2*deriv (fun y => deriv (pulse g a k t) y) z := by
  have dt : (fun s => deriv (fun r => pulse g a k r z) s) =
      (fun s => pulse v a k s z) := funext fun s => (timeD h a k s z).deriv
  have dx : (fun y => deriv (pulse g a k t) y) =
      pulse v (a*(-k)) k t := funext fun y => (spatialD h a k t y).deriv
  rw [dt,dx,(timeD hv _ _ _ _).deriv,(spatialD hv _ _ _ _).deriv]
  linear_combination -a*acc (t-k*z)*hk

def left (g : ℝ → ℝ) (c t z : ℝ) :=
  pulse g 1 1 t z + pulse g (reflected c) (-1) t z
def right (g : ℝ → ℝ) (c t z : ℝ) := pulse g (transmitted c) (1/c) t z

theorem joins (h : ∀ t, HasDerivAt g (v t) t) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    left g c t 0 = right g c t 0 ∧
    deriv (left g c t) 0 = deriv (right g c t) 0 := by
  obtain ⟨value,normal⟩ := (solve (R:=reflected c) (T:=transmitted c) hc).mpr ⟨rfl,rfl⟩
  constructor
  · simp only [left,right,pulse,mul_zero,sub_zero]
    linear_combination g t*value
  · have d := ((spatialD h 1 1 t 0).add (spatialD h (reflected c) (-1) t 0)).deriv
    have dl : deriv (left g c t) 0 = _ := d
    have dr : deriv (right g c t) 0 = _ := (spatialD h (transmitted c) (1/c) t 0).deriv
    rw [dl,dr]
    simp only [mul_zero,sub_zero]
    linear_combination -v t*normal

/-- Time-resolved transmitted flux per unit squared bond projection.
Here −(time derivative)(normal derivative) is the principal energy current. -/
theorem exitFlux (h : ∀ t, HasDerivAt g (v t) t) {c : ℝ} (hc : 0 < c) (t z : ℝ) :
    -(deriv (fun s => right g c s z) t) * deriv (right g c t) z =
      through c * v (t-(1/c)*z)^2 := by
  have dr : deriv (right g c t) z = _ := (spatialD h (transmitted c) (1/c) t z).deriv
  rw [dr]
  simp only [right,(timeD h _ _ _ _).deriv]
  rw [← (balance hc).1]
  ring

theorem pulseBudget (w : ℝ) :
    returned*w^2 + fastPower*w^2 + slowPower*w^2 = w^2 := by
  linear_combination w^2*conservation

end LightDeflection.Boundary
