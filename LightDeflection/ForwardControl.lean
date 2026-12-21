import LightDeflection.ReceiverTest
import LightDeflection.ForwardVisibility
import LightDeflection.PairTransport
noncomputable section
namespace LightDeflection.MaxwellReuse
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.PulseSpeed


theorem highSignal {y : ℝ} (hy : High y) (j : CubicSite) (s : ℝ) :
    Modes.signal (-y) 1 (ratio y) (trace j s) 0 ≠ 0 := by
  have p := visibleNegative (L:=22) (by norm_num) (by norm_num)
    (by linarith [hy.1,Real.pi_pos] : 0 < y) hy.2.1 hy.2.2.2.2
  rw [scoreStart]
  exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr fun h =>
    (separated p).ne (congrArg Complex.re h))

theorem controlValue {y : ℝ} (h : D t₀ y = 0) (j : CubicSite) (s : ℝ) (N : ℕ) :
    amplitude y control N = amplitude y (trace j s) 0 := by
  have z : drive 22 (-y) 1 (ratio y) control = fun _ => 0 := by
    funext k; simp [drive,homogeneous]
  rw [amplitude,amplitude,normalizedLaw h control N,z,demod]
  simp only [Finset.sum_const_zero,add_zero,pow_zero,one_mul]
  obtain ⟨p,q,r,t⟩ := start j s
  unfold Modes.signal
  rw [p,q,r,t]; rfl

theorem controlOrder {y x : ℝ} (hy : High y) (hx : Low x) (N : ℕ) :
    0 < ‖amplitude y control N‖ ∧
    10*‖amplitude y control N‖ < ‖amplitude x control N‖ := by
  rw [controlValue hy.2.2.2.2 0 0,controlValue hx.2.2 0 0]
  refine ⟨?_,launchOrder hy hx 0 0 0 (Or.inl rfl)⟩
  rw [amplitude,normalizedSize,demod,pow_zero,one_mul]
  have t : speedWeight y < 0 := by linarith [largeWeight hy]
  exact div_pos (norm_pos_iff.mpr (highSignal hy _ _))
    (mul_pos (by norm_num) (abs_pos.mpr t.ne))

theorem fluxSplit {y x : ℝ} (hy : High y) (hx : Low x)
    {u v k : ℂ} (nz : 0 < ‖u‖) (gap : 10*‖u‖ < ‖v‖)
    (hk : Complex.normSq k = 1) (neg : k.im < 0) :
    let z := alpha*circle (-y)
    let w := alpha*circle (-x)
    0 < harmonic z k u ∧ 36*harmonic z k u < harmonic w k v ∧
      0 < combined z w k u v := by
  intro z w
  have a : z.im < 0 := negativeBranch (visibleNegative (L:=22) (by norm_num) (by norm_num)
    (by linarith [hy.1,Real.pi_pos] : 0 < y) hy.2.1 hy.2.2.2.2)
    (neg_lt_neg hy.2.1) (by linarith [hy.1,Real.pi_pos])
  have b : w.im < -0.36 := lowIm hx
  have zn : -1 ≤ z.im := by simpa only [z,labNorm] using (abs_le.mp (Complex.abs_im_le_norm z)).1
  have wn : -1 ≤ w.im := by simpa only [w,labNorm] using (abs_le.mp (Complex.abs_im_le_norm w)).1
  have vp : 0 < ‖v‖ := by linarith
  have uv : 100*‖u‖^2 < ‖v‖^2 := by nlinarith [mul_pos (sub_pos.mpr gap) (show 0 < ‖v‖ + 10*‖u‖ by positivity)]
  have e := Complex.abs_re_le_norm (u * star v)
  rw [norm_mul,norm_star] at e
  have d : (z.im+w.im)*dotR u v ≤ 2*‖u‖*‖v‖ := by
    have l : -(‖u‖*‖v‖) ≤ dotR u v := (abs_le.mp e).1
    linarith only [mul_le_mul_of_nonpos_left l (by linarith : z.im+w.im ≤ 0),
      mul_le_mul_of_nonneg_right (show -2 ≤ z.im+w.im by linarith) (mul_pos nz vp).le]
  have g := mul_neg_of_pos_of_neg (sq_pos_of_pos nz) a
  have f := mul_lt_mul_of_pos_left b (sq_pos_of_pos vp)
  rw [interference _ _ _ _ _ hk,harmonicFlux,harmonicFlux,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
  refine ⟨mul_pos_of_neg_of_neg (by linarith only [g]) neg,?_,?_⟩
  · rw [← mul_assoc]
    exact mul_lt_mul_of_neg_right (by
      linarith only [f,uv,mul_le_mul_of_nonneg_left zn (sq_nonneg ‖u‖)]) neg
  · have t : ‖u‖^2*z.im + ‖v‖^2*w.im + (z.im+w.im)*dotR u v < 0 := by
      linarith only [d,g,f,mul_lt_mul_of_pos_right gap vp,sq_pos_of_pos vp]
    linarith only [mul_pos_of_neg_of_neg t neg]

/-- Only the reconstructed forward pair. The other two modes and any
nonlinear transfer are excluded from this comparison. -/
theorem forwardControl {y x : ℝ} (hy : High y) (hx : Low x)
    {d : ℤ} (lo : 1 ≤ d) (hi : d ≤ 2) (n : ℕ) :
    let z := alpha*circle (-y)
    let w := alpha*circle (-x)
    let k := circle (-(d:ℝ)*pivot)
    let u := z^n * amplitude y control n
    let v := w^n * amplitude x control n
    0 < harmonic z k u ∧ 36*harmonic z k u < harmonic w k v ∧
      0 < combined z w k u v := by
  intro z w k u v
  have sign : k.im < 0 := by
    have e : (d:ℝ) = 1 ∨ (d:ℝ) = 2 := by exact_mod_cast (show d = 1 ∨ d = 2 by omega)
    change Real.sin (-(d:ℝ)*(Real.pi/3)) < 0
    rw [neg_mul,Real.sin_neg]
    apply neg_neg_of_pos
    apply Real.sin_pos_of_pos_of_lt_pi <;> rcases e with g|g <;> rw [g] <;> linarith [Real.pi_pos]
  have r : ‖u‖ = ‖amplitude y control n‖ := by
    rw [show u = (alpha*circle (-y))^n * amplitude y control n from rfl,
      norm_mul,norm_pow,labNorm,one_pow,one_mul]
  have p : ‖v‖ = ‖amplitude x control n‖ := by
    rw [show v = (alpha*circle (-x))^n * amplitude x control n from rfl,
      norm_mul,norm_pow,labNorm,one_pow,one_mul]
  exact fluxSplit hy hx (by rw [r]; exact (controlOrder hy hx n).1)
    (by rw [r,p]; exact (controlOrder hy hx n).2) (norm_unit (unit_circle _)) sign

attribute [local irreducible] Carrier.energy

theorem received {y x : ℝ} (hy : High y) (hx : Low x) (j : CubicSite) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ d ∈ advancing,
    let q := receiver j s d
    0 < Carrier.energy (lit (setup j) s) 1 (nb j d) ∧
    0 < ‖amplitude y q 1‖ ∧ 160*‖amplitude y q 1‖ < ‖amplitude x q 1‖ := by
  filter_upwards [environment] with s hb
  intro d hd q
  have r := (Finset.mem_filter.mp hd).2
  refine ⟨?_,receiverOrder hy hx j hb.1 d r⟩
  apply visibleEnergy (q:=lit (setup j) s) (n:=1) (i:=nb j d)
  · have k : Starting (lit (setup j) s) j s ((beam exampleLaunch pivot 1).chi j 0) :=
      initial exampleLaunch pivot (tandemTip j) s
    exact (toAxial (k.now _ (by rw [stepDepth,← rise]; omega)) (hb.1.axis 1 _)).1
  · left
    exact right_ne_zero_of_mul (firstSamples j hb.1 d r).2.2.1

/-- A fixed receiver which returns to rest must cancel its entire first
reading. This uses only convergence of ordered partial sums. -/
theorem passage {y : ℝ} (h : D t₀ y = 0) (q : Trace)
    (u : Tendsto q.u atTop (𝓝 0)) (v : Tendsto q.v atTop (𝓝 0)) :
    Tendsto (transferSum y q) atTop (𝓝 (-amplitude y q 1)) := by
  have z : Tendsto (fun n => readout y (q.u n) (q.v n) (q.u (n+1)) (q.v (n+1)))
      atTop (𝓝 0) := by
    have r := u.comp (tendsto_add_atTop_nat 1)
    have t := v.comp (tendsto_add_atTop_nat 1)
    simp only [Function.comp_def] at r t
    have p := ((tendsto_const_nhds (x:=(1:ℂ))).mul
      ((r.const_mul (alpha*circle (-y))).sub (u.const_mul (star alpha)))).add
      (((t.const_mul (beta*circle (-y))).sub (v.const_mul (star beta))).const_mul (ratio y:ℂ))
    simpa only [readout,normalize,rowPick,score,mul_zero,sub_zero,add_zero,zero_div]
      using p.div_const (2*Complex.I*(speedWeight y:ℂ))
  have a : Tendsto (amplitude y q) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    rw [tendsto_zero_iff_norm_tendsto_zero] at z
    exact z.congr' (by filter_upwards with n; exact (sampleNorm y q n).symm)
  have b := (a.comp (tendsto_add_atTop_nat 1)).sub_const (amplitude y q 1)
  rw [zero_sub] at b
  apply b.congr'
  filter_upwards with n
  change amplitude y q (n+1) - amplitude y q 1 = _
  rw [shiftLaw h q n,add_sub_cancel_left]

end LightDeflection.MaxwellReuse
