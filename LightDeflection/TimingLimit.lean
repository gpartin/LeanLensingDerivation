import LightDeflection.EntranceRead
noncomputable section
namespace LightDeflection.EntranceTiming
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic hiding ratio
open LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes hiding A B
open LightDeflection.PulseSpeed
open LightDeflection.MaxwellReuse
open LightDeflection.PulseComparison
set_option maxHeartbeats 700000

theorem maxwellValue : Real.sqrt 2 * Wave.freq direction / 2 = Real.sqrt 12 := by
  have p := Wave.freq_sq direction
  rw [show Wave.inner3 direction direction = 2 by norm_num [Wave.inner3,LightDeflection.Dynamic.direction]] at p
  have u : (Real.sqrt 2 * Wave.freq direction / 2)^2 = 12 := by
    rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num),p]; norm_num
  have v : 0 ≤ Wave.freq direction := Real.sqrt_nonneg _
  exact (Real.sqrt_sq (show 0 ≤ Real.sqrt 2 * Wave.freq direction / 2 by positivity)).symm.trans
    (congrArg Real.sqrt u)

theorem sinForm (x : ℝ) : Real.sin x = Real.sinc x*x := by
  by_cases e : x = 0
  · simp [e]
  rw [Real.sinc_of_ne_zero e, div_mul_cancel₀ _ e]

theorem rateLimit : Tendsto ratioAt (𝓝[≠] 0) (𝓝 (Real.sqrt 12)) := by
  have y : Tendsto (Wave.phaseStep direction) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [Wave.step_zero] using
      ((Wave.phase_derivative direction).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ)))
  have x : Tendsto (fun e : ℝ => 2*e) (𝓝[≠] 0) (𝓝 0) := by
    have h : Tendsto (fun e : ℝ => e) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using h.const_mul 2
  have p := Real.continuous_sinc.continuousAt.tendsto.comp y
  have q := Real.continuous_sinc.continuousAt.tendsto.comp x
  rw [Real.sinc_zero] at p q
  have r := ((p.mul (Wave.frequency_limit direction)).const_mul (Real.sqrt 2)).div
    (q.mul_const 2) (by norm_num)
  rw [one_mul,one_mul,maxwellValue] at r
  apply r.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  have nz : e ≠ 0 := he
  change Real.sqrt 2 * (Real.sinc (Wave.phaseStep direction e) *
    (Wave.phaseStep direction e / (e*Wave.tick))) / (Real.sinc (2*e)*2) = ratioAt e
  rw [ratioAt,sinForm,sinForm (2*e)]
  simp only [div_eq_mul_inv,mul_inv]
  field_simp

theorem launchLimit (a : ℝ → Launch) (i : ℝ → CubicSite) (s : ℝ → ℝ) :
    Tendsto (fun e => incidentRate (packet (a e) e (tandem (i e)) (depth (i e)) (s e)) 0 (i e))
      (𝓝[≠] 0) (𝓝 (Real.sqrt 12)) := by
  apply rateLimit.congr'
  filter_upwards with e
  symm
  refine incidentExact (a e) e (tandem (i e)) (depth (i e)) (s e) 0 (i e) (Finset.Subset.refl _) ?_
  intro j hj
  change j ∈ tandem (i e) at hj
  simp only [tandem,Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with h|h <;> rw [h]
  rw [retreat]; omega

end LightDeflection.EntranceTiming
