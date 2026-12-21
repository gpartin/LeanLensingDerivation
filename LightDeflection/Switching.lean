import LightDeflection.OpticalBound

/-! Arbitrarily switching readouts of the linearized phase. -/
noncomputable section
namespace LightDeflection.OpticalBound
open Filter Topology LeanMetric.Rays

variable {s b L : ℕ → ℝ}

private theorem arctanLimit {t H : ℕ → ℝ} {c : ℝ}
    (p : ∀ n, 0 < t n) (small : Tendsto t atTop (𝓝 0)) (lim : Tendsto H atTop (𝓝 c)) :
    Tendsto (fun n => Real.arctan (t n * H n) / t n) atTop (𝓝 c) := by
  have z := small.mul lim
  rw [zero_mul] at z
  have d := Real.hasDerivAt_arctan (0:ℝ)
  have h := lim.mul ((continuousAt_dslope_same.mpr d.differentiableAt).tendsto.comp z)
  rw [dslope_same,d.deriv] at h
  norm_num at h
  apply h.congr'
  filter_upwards with n
  rw [eq_div_iff (p n).ne']
  have v := sub_smul_dslope Real.arctan 0 (t n * H n)
  rw [sub_zero,smul_eq_mul,Real.arctan_zero,sub_zero] at v
  exact (mul_comm _ _).trans ((mul_assoc _ _ _).symm.trans v)

/-- The weak strength and the distant endpoints may tend to their
limits together. Only the dimensionless ratios enter. -/
theorem alongSequence (r : ℝ) (hs : ∀ n, 0 < s n) (hb : ∀ n, 0 < b n)
    (hl : ∀ n, 0 < L n) (far : Tendsto (fun n => b n / L n) atTop (𝓝 0))
    (weak : Tendsto (fun n => s n * mu / b n) atTop (𝓝 0)) :
    Tendsto (fun n => angle r mu (b n) (L n) (s n) / (s n * mu / b n))
      atTop (𝓝 (-2*r)) := by
  have cos : Tendsto (fun n => L n / dist (b n) (L n)) atTop (𝓝 1) := by
    have h := (((far.pow 2).add_const 1).sqrt).inv₀ (by norm_num)
    norm_num at h
    apply h.congr'
    filter_upwards with n
    have e : (b n / L n)^2+1 = (b n^2+L n^2)/L n^2 := by
      have := hl n
      field_simp
    rw [e,Real.sqrt_div (by positivity),Real.sqrt_sq (hl n).le,inv_div,dist]
  have z := (((weak.mul far).mul cos).const_mul r).const_add 1
  simp only [zero_mul,mul_zero,add_zero] at z
  have h := (cos.const_mul (-2*r)).div z one_ne_zero
  rw [mul_one,div_one] at h
  have p (n : ℕ) := div_pos (mul_pos (hs n) mu_pos) (hb n)
  apply (arctanLimit p weak h).congr'
  filter_upwards with n
  have bn := hb n
  have ln := hl n
  have den : 1+r*(s n*mu/b n*(b n/L n)*(L n/dist (b n) (L n))) =
      1+s n*(r*mu/dist (b n) (L n)) := by
    congr 1
    field_simp
  rw [Pi.div_apply,den,angle,exitHeading,← mul_div_assoc]
  congr 2
  unfold dist
  ring

/-- The weights need no derivative, continuity or limit and may depend
on all observation parameters. Even a subsequence cannot approach −4. -/
theorem switching (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (hu : ∀ n, w n ≤ 1)
    (hs : ∀ n, 0 < s n) (hb : ∀ n, 0 < b n)
    (hl : ∀ n, 0 < L n) (far : Tendsto (fun n => b n / L n) atTop (𝓝 0))
    (weak : Tendsto (fun n => s n * mu / b n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, -2.02976 <
      ((1-w n)*angle eta mu (b n) (L n) (s n) + w n*angle innerEta mu (b n) (L n) (s n)) /
        (s n * mu / b n) := by
  have f := alongSequence eta hs hb hl far weak
  have g := alongSequence innerEta hs hb hl far weak
  filter_upwards [f.eventually_const_lt (by linarith [coefficient.1] : -2.02976 < -2*eta),
    g.eventually_const_lt innerCoefficient.1] with n hn kn
  rw [add_div,mul_div_assoc,mul_div_assoc (w n)]
  rcases (hw n).eq_or_lt with eq|lt
  · simpa [← eq] using hn
  · linarith only [mul_le_mul_of_nonneg_left hn.le (sub_nonneg.mpr (hu n)),
      mul_lt_mul_of_pos_left kn lt]

end LightDeflection.OpticalBound
