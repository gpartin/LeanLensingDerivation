import LightDeflection.ModalFlux

noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Move the phase origin to any zero of the single uncoupled row. -/
theorem moveOrigin (a : ℂ) (x y : ℝ) :
    LeanMetric.shift (a*circle x) (y-x) = LeanMetric.shift a y - LeanMetric.shift a x := by
  simp only [LeanMetric.shift,Complex.mul_re,Complex.mul_im,circle,Real.cos_sub,Real.sin_sub]
  linear_combination 2*(a.im*Real.sin y - a.re*Real.cos y)*(Real.sin_sq_add_cos_sq x)

theorem shiftRegular (a : ℂ) (x : ℝ) (h : a.im ≠ 0) (p : LeanMetric.shift a x = 0) :
    (a * circle x).im ≠ 0 := by
  have e : (a * circle x).re = a.re := by
    unfold LeanMetric.shift at p
    simp only [Complex.mul_re,circle]
    linarith
  have f : Complex.normSq (a*circle x) = Complex.normSq a := by
    rw [map_mul,norm_unit (unit_circle x),mul_one]
  rw [Complex.normSq_apply,Complex.normSq_apply,e] at f
  intro z
  rw [z] at f
  nlinarith [sq_pos_of_ne_zero h]

/-- At any phase origin, including gapped branches. Only the
positive-frequency side of the spatial parameter must solve the rows. -/
theorem allSlopes (a₁ b₁ : ℂ) (r p : ℝ) (a0 : a₁.im ≠ 0) (b0 : b₁.im ≠ 0) (x t : ℝ → ℝ) (v : ℝ) (hx : HasDerivAt x v 0)
    (ht : HasDerivAt t 0 0) (t0 : t 0 = 0)
    (eq : ∀ᶠ k in 𝓝[>] (0:ℝ), det a₁ b₁ r p (t k) (x k) = 0) :
    v = 0 := by
  have row (a : ℂ) (m : ℝ) : HasDerivAt (fun k => LeanMetric.shift a (x k) - t k*m)
      (2*(a*circle (x 0)).im*v) 0 := by
    have h := shift_slope (a*circle (x 0)) (fun k => x k - x 0) v
      (hx.sub_const (x 0)) (sub_self _)
    simp_rw [moveOrigin] at h
    simpa using! (h.add_const (LeanMetric.shift a (x 0))).sub (ht.mul_const m)
  have prod := ((row a₁ (m11 p)).mul (row b₁ (m22 r))).sub
    ((ht.mul_const (LeanMetric.mix r p)).pow 2)
  have q := prod.continuousAt.continuousWithinAt (s := Set.Ioi 0)
  have at0 := tendsto_nhds_unique (q.tendsto.congr' eq)
    (tendsto_const_nhds (x := (0:ℝ)))
  have slopeLim := prod.tendsto_slope_zero_right
  rw [at0] at slopeLim
  simp only [zero_add] at slopeLim
  have z := tendsto_nhds_unique (slopeLim.congr' (f₂ := fun _ => (0:ℝ)) (by
    filter_upwards [eq] with k h
    change k⁻¹ • (det a₁ b₁ r p (t k) (x k) - 0) = 0
    rw [h,sub_self,smul_zero])) tendsto_const_nhds
  simp [t0] at at0 z
  by_contra vn
  by_cases a : LeanMetric.shift a₁ (x 0) = 0
  · have u := shiftRegular _ _ a0 a
    by_cases b : LeanMetric.shift b₁ (x 0) = 0
    · apply vn
      apply LeanMetric.slow _ _ r p u (shiftRegular _ _ b0 b)
        (fun k => x k - x 0) t v (hx.sub_const _) (sub_self _) ht t0
      filter_upwards [eq] with k h
      simpa only [det,moveOrigin,a,b,sub_zero] using h
    · simp [a,b,vn] at z
      exact u z
  · have b := at0.resolve_left a
    have w := shiftRegular _ _ b0 b
    simp [a,b,vn] at z
    exact w z

theorem diagonalSlope (x : ℝ → ℝ) (v : ℝ) (hx : HasDerivAt x v 0)
    (eq : ∀ᶠ k in 𝓝[>] (0:ℝ), shell (symbol k) (x k)) :
    v = 0 := by
  obtain ⟨_,_,_,a,_,b,_⟩ := reference_rotors
  apply allSlopes alpha beta radius0 pop0 a.ne' b.ne' x (fun k => dt^2*symbol k) v hx _ _ eq
  · simp_rw [diagonal]
    simpa using! (((((hasDerivAt_id' (0:ℝ)).cos.const_sub 1).const_mul 32).add
      ((((hasDerivAt_id' (0:ℝ)).const_mul 2).cos.const_sub 1).const_mul 4)).const_mul (dt^2))
  · simp [diagonal]

end LightDeflection.Dynamic.Flyby.Modes
