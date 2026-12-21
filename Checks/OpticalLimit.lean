import Checks.PitchScan
noncomputable section
namespace LightDeflection.OpticalLimit
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic hiding ratio forward
open LightDeflection.Dynamic.Flyby LightDeflection.MaxwellReuse LightDeflection.PulseComparison
open LightDeflection.PitchScan
open LightDeflection.PulseSpeed (a)
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 300000
local notation "𝓕" => 𝓝[>] (0 : ℝ)

private theorem accepted : ∀ᶠ k in 𝓕, k ∈ PitchScan.band := Ioc_mem_nhdsGT Real.pi_pos

private theorem smallT : Tendsto t 𝓕 (𝓝 0) := by
  have h : t 0 = 0 := by simp [t,Modes.diagonal]
  have w := tc.tendsto 0
  rw [h] at w
  exact w.mono_left nhdsWithin_le_nhds

theorem smallPol : Tendsto pol 𝓕 (𝓝 0) := by
  have h : Tendsto (fun k => 0.84 * t k) 𝓕 (𝓝 0) := by
    simpa using smallT.const_mul (0.84:ℝ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (accepted.mono fun _ hk => (PitchScan.eigen hk).1.le) (accepted.mono fun _ hk => (PitchScan.mixing hk).1.le)

private theorem realPart : Tendsto (fun k => (alpha * circle (-freq k)).re) 𝓕 (𝓝 alpha.re) := by
  have h : Tendsto (fun k => t k * PulseSpeed.A) 𝓕 (𝓝 0) := by
    simpa using smallT.mul_const PulseSpeed.A
  have z : Tendsto (fun k => a (freq k)) 𝓕 (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (accepted.mono fun _ hk => (PitchScan.eigen hk).2.1.le) ?_
    filter_upwards [accepted] with k hk
    obtain ⟨p,d⟩ := PitchScan.spec hk
    have w := (PitchScan.sep hk).1 _ (Set.Ioo_subset_Icc_self p)
    unfold detK at d
    apply sub_nonpos.mp
    exact nonpos_of_mul_nonneg_left (show 0 ≤ u k (freq k)*v k (freq k)
      by linarith [sq_nonneg (j k)]) w
  have w : Tendsto (fun k => alpha.re - a (freq k)/2) 𝓕 (𝓝 alpha.re) := by
    simpa using (tendsto_const_nhds (x := alpha.re) (f := 𝓕)).sub (z.div_const 2)
  apply w.congr'
  filter_upwards with k
  simp only [a,shiftReal]
  ring

private theorem negligible {p g : ℝ → ℝ} (hp : Tendsto p 𝓕 (𝓝 0))
    (hg : ∀ᶠ k in 𝓕, -1 ≤ g k ∧ g k ≤ 1) :
    Tendsto (fun k => p k ^ 2 * g k) 𝓕 (𝓝 0) := by
  have h : Tendsto (fun k => p k ^ 2) 𝓕 (𝓝 0) := by simpa using hp.pow 2
  have n : Tendsto (fun k => -(p k ^ 2)) 𝓕 (𝓝 0) := by simpa using h.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' n h ?_ ?_
  · filter_upwards [hg] with k hk
    simpa using mul_le_mul_of_nonneg_left hk.1 (sq_nonneg (p k))
  · filter_upwards [hg] with k hk
    simpa using mul_le_mul_of_nonneg_left hk.2 (sq_nonneg (p k))

theorem weightLimit : Tendsto wt 𝓕 (𝓝 (-alpha.im)) := by
  have h : Tendsto (fun k => 1 - (alpha * circle (-freq k)).re^2) 𝓕 (𝓝 (alpha.im^2)) := by
    rw [show alpha.im^2 = 1-alpha.re^2 by linarith [unitParts reference_rotors.1]]
    exact tendsto_const_nhds.sub (realPart.pow 2)
  have x := h.sqrt.neg
  rw [Real.sqrt_sq (by linarith [alphaBounds.2.2.1] : 0 ≤ alpha.im)] at x
  have i : Tendsto (fun k => (alpha * circle (-freq k)).im) 𝓕 (𝓝 (-alpha.im)) := by
    apply x.congr'
    filter_upwards [accepted] with k hk
    have w := unitParts (show unit (alpha*circle (-freq k)) by
      unfold unit
      rw [star_mul,mul_assoc,← mul_assoc (star alpha),show star alpha*alpha = 1 from reference_rotors.1,one_mul]
      exact unit_circle _)
    have s : (alpha * circle (-freq k)).im < 0 := by linarith [(PitchScan.mixing hk).2]
    rw [show 1 - (alpha * circle (-freq k)).re^2 = (alpha * circle (-freq k)).im^2 by
      linarith only [w],Real.sqrt_sq_eq_abs,abs_of_neg s,neg_neg]
  have d := negligible (g := fun k => (beta * circle (-freq k)).im) smallPol
    (Eventually.of_forall fun k => imRange beta reference_rotors.2.1 (freq k))
  unfold wt
  have r := i.add d
  rw [add_zero] at r
  exact r

private theorem idL : Tendsto (fun k : ℝ => k) 𝓕 (𝓝 0) := nhdsWithin_le_nhds

private theorem sincL : Tendsto Real.sinc 𝓕 (𝓝 1) := by
  simpa using (Real.continuous_sinc.tendsto 0).mono_left
    (show 𝓕 ≤ 𝓝 (0:ℝ) from nhdsWithin_le_nhds)

theorem slopeLimit : Tendsto (fun k => forward k / k) 𝓕 (𝓝 (48 * dt^2)) := by
  have c := (Real.continuous_cos.tendsto 0).comp idL
  have l := (sincL.mul ((c.const_mul 16).const_add 32)).const_mul (dt^2)
  rw [Real.cos_zero,show dt^2 * (1 * (32+16*1)) = 48*dt^2 by ring] at l
  apply l.congr'
  filter_upwards [accepted] with k hk
  simp only [Function.comp_apply,Real.sinc_of_ne_zero hk.1.ne',forward,Real.sin_two_mul]
  ring

theorem symbolLimit : Tendsto (fun k => t k / k^2) 𝓕 (𝓝 (24 * dt^2)) := by
  have c := (Real.continuous_sinc.tendsto (0/2)).comp (idL.div_const 2)
  have l := (((c.pow 2).const_mul 16).add ((sincL.pow 2).const_mul 8)).const_mul (dt^2)
  rw [zero_div,Real.sinc_zero,show dt^2 * (16*1^2 + 8*1^2) = 24*dt^2 by ring] at l
  apply l.congr'
  filter_upwards [accepted] with k hk
  have p := hk.1
  have dbl (x : ℝ) : Real.cos (2*x) = 1 - 2 * Real.sin x ^ 2 := by
    linarith [Real.cos_two_mul' x,Real.sin_sq_add_cos_sq x]
  simp only [Function.comp_apply,Real.sinc_of_ne_zero p.ne',
    Real.sinc_of_ne_zero (by positivity : k/2 ≠ 0),t,Modes.diagonal,dbl,
    show Real.cos k = 1-2*Real.sin (k/2)^2 by
      have r := dbl (k/2)
      rwa [show 2*(k/2)=k by ring] at r]
  field_simp
  ring

open ModeIndex (deltaA deltaB deltaM deltaShift)

theorem forceLimit : Tendsto (fun k => force k / k^2) 𝓕 (𝓝 (-(24 * dt^2 * deltaA))) := by
  have p : Tendsto (fun k => pol k / k) 𝓕 (𝓝 0) := by
    have h : Tendsto (fun k => 0.84 * (t k/k^2) * k) 𝓕 (𝓝 0) := by
      simpa using (symbolLimit.const_mul 0.84).mul idL
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
    · filter_upwards [accepted] with k hk
      exact div_nonneg (PitchScan.eigen hk).1.le hk.1.le
    · filter_upwards [accepted] with k hk
      have r := hk.1
      have q := (PitchScan.mixing hk).1
      field_simp
      exact q.le
  have h := negligible (g := fun k => deltaShift (freq k)) p (by
    filter_upwards with k
    obtain ⟨c,d,e,f⟩ := ModeIndex.rotorBounds
    have lo := mul_le_mul_of_nonneg_left (Real.neg_one_le_sin (freq k)) e.le
    have hi := mul_le_mul_of_nonneg_left (Real.sin_le_one (freq k)) e.le
    have b : 1-Real.cos (freq k) + Matter.C / Matter.S * Real.sin (freq k) ∈
        Set.Icc (-3:ℝ) 3 := by
      constructor <;> linarith only [lo,hi,f,Real.neg_one_le_cos (freq k),Real.cos_le_one (freq k)]
    unfold deltaShift
    constructor <;> linarith only [d,mul_le_mul_of_nonneg_left b.1 c.le,
      mul_le_mul_of_nonneg_left b.2 c.le])
  have z := (smallPol.const_mul (2*deltaM)).const_sub deltaA
  have w := h.sub (symbolLimit.mul (z.add ((smallPol.pow 2).const_mul deltaB)))
  simp only [mul_zero,sub_zero,zero_pow (by decide : 2 ≠ 0),add_zero,zero_sub] at w
  apply w.congr'
  filter_upwards with k
  simp only [force,div_pow]
  ring

private theorem apos : 0 < PulseSpeed.A := by linarith [constants.1]
private theorem stepPos : 0 < dt := by norm_num [dt]

theorem stiffLimit : Tendsto stiffK 𝓕 (𝓝 PulseSpeed.A) := by
  have w := ((((smallPol.const_mul radius0).const_sub pop0).pow 2).div_const 361).const_add 1
  simp only [mul_zero,sub_zero] at w
  exact w

private theorem transfer {g : ℝ → ℝ} {y : ℝ} (h : Tendsto g 𝓕 (𝓝 y)) :
    Tendsto (fun k => 2 * crossK k * g k / ((forward k / k)^2 * stiffK k))
      𝓕 (𝓝 (2 * y / (48 * dt^2 * PulseSpeed.A))) := by
  have c : Tendsto crossK 𝓕 (𝓝 (48*dt^2)) := by
    have m : Continuous crossK := by unfold crossK; fun_prop
    have r := m.tendsto 0
    rw [show crossK 0 = 48*dt^2 by simp [crossK]; ring] at r
    exact r.mono_left nhdsWithin_le_nhds
  have a₀ := apos
  have d₀ := stepPos
  rw [show 2*y/(48*dt^2*PulseSpeed.A) =
      2*(48*dt^2)*y / ((48*dt^2)^2*PulseSpeed.A) by field_simp]
  exact ((c.const_mul 2).mul h).div ((slopeLimit.pow 2).mul stiffLimit) (by positivity)

def material (k : ℝ) := 2 * crossK k * (χref * force k) / ((forward k)^2 * stiffK k)

theorem materialLimit : Tendsto material 𝓕 (𝓝 (-(χref * deltaA / PulseSpeed.A))) := by
  have h := transfer (forceLimit.const_mul χref)
  have a₀ := apos
  have d₀ := stepPos
  rw [show 2*(χref * -(24*dt^2*deltaA))/(48*dt^2*PulseSpeed.A) =
      -(χref * deltaA / PulseSpeed.A) by field_simp; ring] at h
  apply h.congr'
  filter_upwards with k
  simp only [material,div_eq_mul_inv,mul_inv_rev]
  by_cases p : k = 0
  · simp [p,forward]
  field_simp

def strength := 4 * ClockBend.factor * (PulseSpeed.A - 1) * alpha.im /
    (48 * dt^2 * PulseSpeed.A^2)

theorem strengthPos : 0 < strength := by
  have h := ClockBend.factorPos
  have g := sub_pos.mpr constants.1
  have x : 0 < alpha.im := by linarith [alphaBounds.2.2.1]
  have a₀ := apos
  have d₀ := stepPos
  unfold strength
  positivity

/-- Weak-source first variation at fixed pitch, followed by the long-period limit. -/
theorem scaled : Tendsto (fun k => k^2 * coeff k) 𝓕 (𝓝 (-strength)) := by
  have f : Tendsto force 𝓕 (𝓝 0) := by
    have h := forceLimit.mul (idL.pow 2)
    simp only [zero_pow (by decide : 2 ≠ 0),mul_zero] at h
    apply h.congr'
    filter_upwards [accepted] with k hk
    exact div_mul_cancel₀ _ (pow_ne_zero 2 hk.1.ne')
  have m := ((stiffLimit.sub_const 1).div stiffLimit apos.ne').mul_const ClockBend.factor
  have h := transfer ((f.const_mul χref).add ((m.const_mul 2).mul weightLimit))
  rw [show 2 * (χref * 0 + 2 * ((PulseSpeed.A-1)/PulseSpeed.A * ClockBend.factor) *
      -alpha.im) / (48 * dt^2 * PulseSpeed.A) = -strength by
        unfold strength
        rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
        simp only [mul_inv_rev]
        ring] at h
  apply h.congr'
  filter_upwards with k
  rw [div_pow,show forward k ^ 2 / k ^ 2 * stiffK k =
      forward k ^ 2 * stiffK k / k ^ 2 by ring,div_div_eq_mul_div]
  simp only [coeff,num,Pi.div_apply]
  ring

theorem outwardLimit : Tendsto coeff 𝓕 atBot := by
  refine tendsto_atBot.mpr fun b => ?_
  have h := scaled.sub ((idL.pow 2).mul_const b)
  have n : -strength - (0:ℝ)^2*b < 0 := by linarith [strengthPos]
  filter_upwards [h.eventually (gt_mem_nhds n)] with k hk
  exact le_of_lt (lt_of_mul_lt_mul_left (sub_neg.mp hk) (sq_nonneg k))

/-- Any readout equal to the integrated first variation at each small positive
pitch has the same obstruction, including the target +4. -/
theorem noFiniteTarget {b : ℝ} (hb : 0 < b) (C : ℝ → ℝ)
    (h : ∀ᶠ k in 𝓕, Tendsto (fun L => b / mu * (-(crossK k / forward k *
      deriv (LightDeflection.angle (PitchScan.response k) mu b L) 0))) atTop (𝓝 (C k)))
    (target : ℝ) : ¬ Tendsto C 𝓕 (𝓝 target) := by
  have r : Tendsto C 𝓕 atBot :=
    outwardLimit.congr' (h.mono fun k hk => tendsto_nhds_unique (integrated hb k) hk)
  intro lim
  obtain ⟨k,hk,lk⟩ := ((r.eventually (eventually_lt_atBot (target-1))).and
    (lim.eventually (lt_mem_nhds (show target-1 < target by linarith)))).exists
  exact (lt_asymm hk lk)

#print axioms materialLimit
#print axioms scaled
#print axioms noFiniteTarget

end LightDeflection.OpticalLimit
