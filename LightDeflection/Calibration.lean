import LightDeflection.Aperture
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology


def waveAngle (e : ℝ) (n : ℕ) (i : CubicSite) :=
  LeanDirac.latticePhase (Wave.scale e direction) i - n*Wave.phaseStep direction e

theorem angleDiff (e : ℝ) (n : ℕ) (i : CubicSite) (d : C19Neighbor) :
    waveAngle e n i - waveAngle e n (nb i d) = e*forward d := by
  have h (j : CubicSite) : waveAngle e n j = e*(depth j:ℝ) - n*Wave.phaseStep direction e := by
    simp [waveAngle,LeanDirac.latticePhase,Fin.sum_univ_three,Wave.scale,direction,depth]
    ring
  rw [h,h,stepDepth,forward]
  push_cast
  ring

private theorem waveProduct (a : Launch) (x y : ℝ) :
    dotR (Wave.carrier (mode a) x 0) (Wave.carrier (mode a) y 0) =
      a.amp^2*Real.cos (x-y) := by
  simp [dotR,Wave.carrier,Wave.profile,Wave.tangent,mode,Complex.mul_re,Real.cos_sub]
  ring

theorem planeFeed (a : Launch) (e : ℝ) (n : ℕ) (i j : CubicSite) :
    feed (beam a e) n 0 i j = 2*a.amp^2*Real.sin (Wave.phaseStep direction e)*
      Real.sin (waveAngle e (n+1) i - waveAngle e (n+1) j) := by
  have w : W (beam a e (n+1)) j = 0 := by
    funext k; fin_cases k <;> simp [wedge,beam,Wave.history,c3Zero,
      LeanDirac.c3Zero]
  have z : feed (beam a e) n 0 i j =
      dotR ((beam a e (n+1)).chi j 0) ((beam a e (n+2)).chi i 0) -
      dotR ((beam a e (n+1)).chi j 0) ((beam a e n).chi i 0) := by
    simp [feed,pullC,pullP,w,adj_formula,dc,dotR,mul_sub]
  have eq (m : ℕ) (p : CubicSite) : (beam a e m).chi p 0 =
      Wave.carrier (mode a) (waveAngle e m p) 0 := rfl
  have t : waveAngle e (n+1) j - waveAngle e (n+2) i =
      Wave.phaseStep direction e - (waveAngle e (n+1) i - waveAngle e (n+1) j) := by
    unfold waveAngle; push_cast; ring
  have t' : waveAngle e (n+1) j - waveAngle e n i =
      -(Wave.phaseStep direction e + (waveAngle e (n+1) i - waveAngle e (n+1) j)) := by
    unfold waveAngle; push_cast; ring
  rw [z,eq,eq,eq,waveProduct,waveProduct,t,t',Real.cos_neg,Real.cos_sub,Real.cos_add]
  ring

theorem planeCurrent (a : Launch) (e : ℝ) (n : ℕ) (i : CubicSite) (d : C19Neighbor) :
    current (beam a e) n 0 i d = c19Weight d * (2*a.amp^2*Real.sin (Wave.phaseStep direction e)) *
      Real.sin (e*forward d) := by
  rw [current,planeFeed,planeFeed,← neg_sub (waveAngle e (n+1) i) (waveAngle e (n+1) (nb i d)),
    angleDiff,Real.sin_neg]
  ring

theorem planeDirection (a : Launch) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ n i,
      reading (beam a e) n 0 i sideways = 0 ∧ 0 < reading (beam a e) n 0 i forward := by
  have z : Wave.phaseStep direction 0 = 0 := by simp [Wave.phaseStep]
  have pos : 0 < Wave.tick * Wave.freq direction := by
    have p := Wave.freq_sq direction
    rw [show Wave.inner3 direction direction = 2 by norm_num [Wave.inner3,direction]] at p
    have r : 0 < Wave.freq direction := by
      have h : 0 ≤ Wave.freq direction := Real.sqrt_nonneg _
      nlinarith
    exact mul_pos (by change (0:ℝ) < 1/19; norm_num) r
  have slope := (Wave.phase_derivative direction).tendsto_slope_zero_right
  have upper := (Wave.phase_derivative direction).continuousAt.eventually
    (gt_mem_nhds (show Wave.phaseStep direction 0 < Real.pi by rw [z]; exact Real.pi_pos))
  filter_upwards [slope.eventually (lt_mem_nhds pos),self_mem_nhdsWithin,
    upper.filter_mono nhdsWithin_le_nhds,
    (gt_mem_nhds (show (0:ℝ) < Real.pi/2 by positivity) : Set.Iio (Real.pi/2) ∈ 𝓝 (0:ℝ))
      |> mem_nhdsWithin_of_mem_nhds] with e he hp hu hs
  change 0 < e at hp
  change e < Real.pi/2 at hs
  simp only [zero_add,z,sub_zero,smul_eq_mul] at he
  have h := Real.sin_pos_of_pos_of_lt_pi (pos_of_mul_pos_right he (inv_nonneg.mpr hp.le)) hu
  intro n i
  have refl (d) : forward (flipDir d) = forward d ∧ sideways (flipDir d) = -sideways d := by
    have r : c19Coord 1 (flipDir d) = c19Coord 2 d ∧ c19Coord 2 (flipDir d) = c19Coord 1 d := by
      revert d; decide
    unfold forward sideways
    rw [r.1,r.2]
    constructor <;> ring
  constructor
  · let f := fun d => sideways d * current (beam a e) n 0 i d
    have eq : (∑ d, f d) = -∑ d, f d := by
      rw [← Finset.sum_neg_distrib]
      exact Fintype.sum_equiv flipDir _ _ fun d => by
        simp only [f,planeCurrent,keepWeight,(refl d).1,(refl d).2,neg_mul,neg_neg]
    exact eq_zero_of_neg_eq eq.symm
  · unfold reading
    have lit := a.lit
    apply Finset.sum_pos'
    · intro d _
      rw [planeCurrent]
      have bound : |forward d| ≤ 2 := by fin_cases d <;> norm_num [forward,c19Coord]
      have wt : 0 < c19Weight d := by unfold c19Weight; split <;> norm_num
      rcases lt_trichotomy (forward d) 0 with neg | zero | pos
      · have t := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr (mul_neg_of_pos_of_neg hp neg))
          (by nlinarith [(abs_le.mp bound).1])
        rw [Real.sin_neg] at t
        exact mul_nonneg_of_nonpos_of_nonpos neg.le (mul_nonpos_of_nonneg_of_nonpos
          (by positivity) (by linarith))
      · rw [zero,zero_mul]
      · have t := Real.sin_pos_of_pos_of_lt_pi (mul_pos hp pos) (by nlinarith [(abs_le.mp bound).2])
        positivity
    · refine ⟨3,Finset.mem_univ _,?_⟩
      rw [planeCurrent,show forward 3 = 1 by norm_num [forward,c19Coord],mul_one]
      have wt : 0 < c19Weight 3 := by norm_num [c19Weight]
      have t := Real.sin_pos_of_pos_of_lt_pi hp (by linarith)
      positivity

/-- An uncut plane carrier is an explicit obstruction to assigning finite
total incident work over infinite detector time. -/
theorem infiniteCarrier (a : Launch) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ i, ¬ Summable (fun n => reading (beam a e) n 0 i forward) := by
  filter_upwards [planeDirection a] with e h
  intro i sum
  have eq (n : ℕ) : reading (beam a e) n 0 i forward = reading (beam a e) 0 0 i forward := by
    simp only [reading,planeCurrent]
  have l : Tendsto (fun _ : ℕ => reading (beam a e) 0 0 i forward) atTop (𝓝 0) :=
    sum.tendsto_atTop_zero.congr (fun n => eq n)
  exact (h 0 i).2.ne (tendsto_nhds_unique l tendsto_const_nhds)

end LightDeflection.Dynamic
