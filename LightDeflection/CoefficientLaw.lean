import LightDeflection.LayerGrowth

/-! Downstream limit with the launch and impact fixed. -/
noncomputable section
namespace LightDeflection.Dynamic.Flyby
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (r : Run) (b t : ℤ)

structure Screens where
  m : ℕ → ℕ
  n : ℕ → ℕ
  ordered : ∀ i, m i < n i
  far : Tendsto m atTop atTop
  fraction : ℝ
  gap : fraction < 1
  ratio : Tendsto (fun i => (m i:ℝ)/(n i:ℝ)) atTop (𝓝 fraction)

theorem secant (y : ℕ → ℝ) {d : ℝ} (h : Tendsto (fun n : ℕ => y n / (n:ℝ)) atTop (𝓝 d))
    (P : Screens) :
    Tendsto (fun i => (y (P.n i) - y (P.m i)) / ((P.n i:ℝ) - P.m i)) atTop (𝓝 d) := by
  have nfar : Tendsto P.n atTop atTop :=
    tendsto_atTop_mono (fun i => (P.ordered i).le) P.far
  have q := ((h.comp nfar).sub ((h.comp P.far).mul P.ratio)).div
    (P.ratio.const_sub 1) (sub_pos.mpr P.gap).ne'
  rw [show (d-d*P.fraction)/(1-P.fraction) = d from
    (div_eq_iff (sub_pos.mpr P.gap).ne').mpr (by ring)] at q
  apply q.congr'
  filter_upwards [P.far.eventually (eventually_gt_atTop 0)] with i hi
  have x : 0 < (P.m i:ℝ) := by exact_mod_cast hi
  have z : (P.m i:ℝ) < P.n i := by exact_mod_cast P.ordered i
  have w := x.trans z
  simp only [Function.comp_def,Pi.div_apply]
  field_simp

def observed (B : ℝ) (P : Screens) (i : ℕ) :=
  coefficientAt r b (cut t (P.m i)) (cut t (P.n i)) B

theorem fromGrowth (h : Chain r b t) (sym : reflected b r.A = r.A)
    {d : ℝ} (g : Tendsto (fun n : ℕ => shift r b (cut t n) / (n:ℝ)) atTop (𝓝 d))
    (B : ℝ) (P : Screens) :
    Tendsto (observed r b t B P) atTop (𝓝 (B*d/mu)) := by
  apply ((secant _ g P).const_mul B |>.div_const mu).congr'
  filter_upwards with i
  have u := twoPlanes r sym (h.passage (P.m i)) (h.passage (P.n i))
  have eq : separation (cut t (P.m i)) (cut t (P.n i)) = (P.n i:ℝ) - P.m i := by
    simp [separation,cut]
  rw [observed,coefficientAt,u.2.deriv,eq]

theorem distantCoefficient (h : Chain r b t) (sym : reflected b r.A = r.A)
    {J F : ℝ} (j : Tendsto (meanRate r b t) atTop (𝓝 J))
    (p : 0 < F) (f : Tendsto (powerAt r t) atTop (𝓝 F)) (B : ℝ) (P : Screens) :
    Tendsto (observed r b t B P) atTop (𝓝 (B*J/(mu*F))) := by
  rw [show B*J/(mu*F) = B*(J/F)/mu by ring]
  exact fromGrowth r b t h sym (centroidGrowth r b t h j p f) B P

theorem fourIff (h : Chain r b t) (sym : reflected b r.A = r.A)
    {J F : ℝ} (j : Tendsto (meanRate r b t) atTop (𝓝 J))
    (p : 0 < F) (f : Tendsto (powerAt r t) atTop (𝓝 F)) (B : ℝ) (P : Screens) :
    Tendsto (observed r b t B P) atTop (𝓝 (-4)) ↔ B*J = -4 * (mu*F) := by
  have d := distantCoefficient r b t h sym j p f B P
  rw [← div_eq_iff (mul_pos mu_pos p).ne']
  exact ⟨fun u => tendsto_nhds_unique d u,fun e => by rwa [e] at d⟩

theorem fadingZero (h : Chain r b t) (sym : reflected b r.A = r.A)
    (fade : Tendsto (layerRate r b t) atTop (𝓝 0)) (B : ℝ) (P : Screens) :
    Tendsto (observed r b t B P) atTop (𝓝 0) := by
  have zero : Tendsto (meanRate r b t) atTop (𝓝 0) := fade.cesaro
  rcases fluxDichotomy r b t h with ⟨F,p,f⟩|big
  · simpa using distantCoefficient r b t h sym zero p f B P
  · have z := (growth r b t h zero).div_atTop big
    have k : Tendsto (fun n : ℕ => shift r b (cut t n) / (n:ℝ)) atTop (𝓝 0) := by
      apply z.congr'
      filter_upwards with n
      simp only [shift,powerAt,light,momentRate]
      ring
    simpa using fromGrowth r b t h sym k B P

end LightDeflection.Dynamic.Flyby
