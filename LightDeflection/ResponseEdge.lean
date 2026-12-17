import LightDeflection.Hits
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

open Stage2

def scalePower (a : Launch) := (2/361:ℝ)^4 * a.amp^2 / 361^2

theorem positivePower (a : Launch) : 0 < scalePower a := by
  have := a.lit
  unfold scalePower
  positivity

def convertedPower (a : Launch) (e : ℝ) (i : CubicSite) (s : ℝ) :=
  ‖(run a e (depth i-4) (history s) 3).psi i 0‖^2

theorem signalLaw (a : Launch) (e : ℝ) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ i, convertedPower a e i s =
      scalePower a * rad s i ^ 2 * pop s (back i) := by
  filter_upwards [environment] with s hs
  intro i
  let c := depth i-4
  have hi : depth i = c+4 := by unfold c; omega
  obtain ⟨_,v,_,_⟩ := second a e c hs.1 i hi
  have u := (first a e c hs.1 (back i) (by rw [retreat]; omega)).1
  unfold convertedPower
  rw [v,u]
  simp only [norm_mul,norm_div,norm_neg,norm_star,gainNorm,mul_pow,div_pow,
    (hs.2 2 i).1,(hs.2 2 (back i)).2,scalePower]
  rw [← Complex.normSq_eq_norm_sq,(launchData a e (back (back i))).1]
  norm_num
  ring

def sensitivity (i : CubicSite) :=
  2*χref*(χref^2*Stage2.slope*c19SliceKernel (back i)-bath*c19SliceKernel i)

theorem responseLaw (a : Launch) (e : ℝ) (i : CubicSite) (hi : back i ≠ 0) :
    HasDerivAt (convertedPower a e i) (scalePower a*sensitivity i) 0 := by
  have dr (j : CubicSite) : HasDerivAt (fun s => rad s j) (-c19SliceKernel j) 0 := by
    simpa [rad,radius] using (((hasDerivAt_id' (0:ℝ)).mul_const (c19SliceKernel j)).const_sub χref)
  have dy := (dr (back i)).pow 2
  have dw := (((dy.sub_const (19^2)).pow 5).const_mul 3).div_const (19^8)
  have dp := (hasDerivAt_const (0:ℝ) K).sub dw
  have h := ((((dr i).pow 2).const_mul (scalePower a)).mul dp)
  have eq : (fun s => convertedPower a e i s) =ᶠ[𝓝 0]
      (fun s => scalePower a * rad s i ^ 2 * (K-w (rad s (back i)^2))) := by
    filter_upwards [signalLaw a e] with s hs
    rw [hs i,pop,population,show FlatClock.L c19SliceKernel (back i) = _
      from c19_slice_kernel_fundamental (back i)]
    simp [hi,rad]
  apply HasDerivAt.congr_of_eventuallyEq _ eq
  convert h using 1
  · funext s
    rfl
  · simp only [Pi.pow_apply,Pi.sub_apply,rad,radius,zero_mul,sub_zero,sensitivity,K,w,Stage2.slope]
    ring

theorem shiftedKernel :
    Tendsto (fun i => latticeRadius i*c19SliceKernel (back i)) cofinite (𝓝 (1/(4*Real.pi))) := by
  let k : CubicSite := fun a => c19Coord a 14
  have shift (i : CubicSite) : back i = i+k := rfl
  have inject : Function.Injective back := by
    intro i j h
    rw [shift,shift] at h
    exact add_right_cancel h
  have far : Tendsto back cofinite cofinite := inject.tendsto_cofinite
  have near := c19_slice_kernel_asymptotic.comp far
  have zero := kernel_decay.comp far
  have low := near.sub (zero.const_mul (latticeRadius k))
  have high := near.add (zero.const_mul (latticeRadius (-k)))
  simp only [Function.comp_def,mul_zero,sub_zero,add_zero] at low high
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
  all_goals
    filter_upwards [near.eventually_const_lt (by positivity : (0:ℝ)<1/(4*Real.pi))] with i hi
    have pos : 0 < c19SliceKernel (back i) :=
      pos_of_mul_pos_right hi (lattice_radius_nonnegative _)
  · have h := lattice_radius_sub_add (back i) i
    rw [show back i-i = k by rw [shift]; abel] at h
    linarith [mul_le_mul_of_nonneg_right h pos.le]
  · have h := lattice_radius_sub_add i (back i)
    rw [show i-back i = -k by rw [shift]; abel] at h
    linarith [mul_le_mul_of_nonneg_right h pos.le]

def farRate (a : Launch) :=
  scalePower a*(2*χref*(χref^2*Stage2.slope-bath))/(4*Real.pi)

theorem distantResponse (a : Launch) (e : ℝ) :
    farRate a < 0 ∧ Tendsto (fun i => latticeRadius i * deriv (convertedPower a e i) 0)
      cofinite (𝓝 (farRate a)) := by
  constructor
  · have neg : χref^2*Stage2.slope-bath < 0 := by norm_num [Stage2.slope,bath,w]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (positivePower a)
      (mul_neg_of_pos_of_neg (by norm_num) neg)) (by positivity)
  · have h := (((shiftedKernel.const_mul (χref^2*Stage2.slope)).sub
      (c19_slice_kernel_asymptotic.const_mul bath)).const_mul (2*χref)).const_mul (scalePower a)
    have eq : (fun i => latticeRadius i * deriv (convertedPower a e i) 0) =ᶠ[cofinite]
        (fun i => scalePower a * (2*χref*(χref^2*Stage2.slope*(latticeRadius i*c19SliceKernel (back i)) -
          bath*(latticeRadius i*c19SliceKernel i)))) := by
      have f : ∀ᶠ i in cofinite, back i ≠ 0 := by
        have inj : Function.Injective back := by
          intro i j h
          funext k
          exact add_right_cancel (show i k+c19Coord k 14=j k+c19Coord k 14 from congrFun h k)
        exact inj.tendsto_cofinite.eventually (eventually_cofinite_ne 0)
      filter_upwards [f] with i hi
      rw [(responseLaw a e i hi).deriv,sensitivity]
      ring
    apply Tendsto.congr' eq.symm
    unfold farRate
    convert h using 2
    ring

theorem weaker (a : Launch) (e : ℝ) :
    ∀ᶠ i in cofinite, deriv (convertedPower a e i) 0 < 0 := by
  obtain ⟨neg,h⟩ := distantResponse a e
  filter_upwards [h.eventually (gt_mem_nhds neg)] with i hi
  by_contra! h
  exact (not_lt_of_ge (mul_nonneg (lattice_radius_nonnegative _) h)) hi

end LightDeflection.Dynamic
