import LightDeflection.GroupVelocity
noncomputable section
namespace LightDeflection.PulseComparison
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic hiding ratio
open LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes hiding A B
open LightDeflection.PulseSpeed
open LightDeflection.MaxwellReuse

set_option maxHeartbeats 900000
/-- The low root requires the other inverse pitch map. Reuse the existing
plane, superposition, local tangent and normalized finite sum machinery. -/
def LowTone (x : ℝ) (q : History) :=
  (∀ n i, tangentAt q n i) ∧ ∀ n i, (q n).chi i 0 =
    alpha^n * circle ((depth i:ℝ)*lowPitch x - n*x)

theorem lowToneExists {y : ℝ} (h : Low y) : ∀ᶠ x in 𝓝 y, ∃ q, LowTone x q := by
  obtain ⟨k,f,r⟩ := lowLaw h
  filter_upwards [r,f.continuousAt.eventually (Ioo_mem_nhds
    (show 0 < lowPitch y by rw [k]; positivity) (show lowPitch y < Real.pi by rw [k]; linarith [Real.pi_pos])),
    Ioo_mem_nhds h.1 (show y < Real.pi by linarith [h.2.1,Real.pi_pos])] with x d px hx
  obtain ⟨l,u⟩ := diagonalBand px.1 px.2
  obtain ⟨U,V,hu,_,p⟩ := planeExists l u (visibleNegative l u hx.1 hx.2 d)
  let X := Modes.plane (lowPitch x) (circle (-x)) U V
  refine ⟨blend U⁻¹ X (stack 0 (fun _ => X) 0), fun n i =>
    blendStep _ (p n i) (stackStep _ _ _ _ _ (by intros; omega)),?_⟩
  intro n i
  have eq : LeanDirac.latticePhase (Wave.scale (lowPitch x) Modes.ray) i = (depth i:ℝ)*lowPitch x := by
    simp [LeanDirac.latticePhase,Wave.scale,Modes.ray,LightDeflection.Dynamic.direction,
      Fin.sum_univ_three,depth]
    ring
  have w : profile (lowPitch x) i = circle ((depth i:ℝ)*lowPitch x) := by
    rw [profile,eq]
    simp [Wave.carrier,mode,exampleLaunch,Wave.profile,Wave.tangent,circle]
  simp only [blend,stack,X,Modes.plane,Matrix.cons_val_zero,Pi.zero_apply,add_zero,w,mul_pow,circlePow]
  rw [show (depth i:ℝ)*lowPitch x - n*x = (n:ℝ)*(-x)+(depth i:ℝ)*lowPitch x by ring,← circleTimes]
  field_simp

open scoped Classical

def lowTone (x : ℝ) : History :=
  if h : ∃ q, LowTone x q then h.choose else fun _ => ⟨0,0⟩

def lowTrain (y ε : ℝ) (m : ℕ) :=
  stack (m:ℂ)⁻¹ (fun j => lowTone (y + ε*PulseSpeed.band m j)) m

def lowCarrierPhase (y : ℝ) (n : ℕ) (i : CubicSite) :=
  alpha^n * circle ((depth i:ℝ)*lowPitch y - n*y)
def lowRead (y : ℝ) (q : History) (n : ℕ) (i : CubicSite) :=
  (q n).chi i 0 / lowCarrierPhase y n i
def lowOffset (y ε ω : ℝ) (n : ℕ) (i : CubicSite) :=
  (depth i:ℝ)*(lowPitch (y+ε*ω)-lowPitch y) - n*ε*ω

theorem lowCarrierNorm (y : ℝ) (n : ℕ) (i : CubicSite) : ‖lowCarrierPhase y n i‖ = 1 := by
  have h := norm_unit reference_rotors.1
  rw [Complex.normSq_eq_norm_sq] at h
  have v : ‖alpha‖ = 1 := by nlinarith [norm_nonneg alpha]
  simp [lowCarrierPhase,norm_pow,v,circleNorm]

theorem lowTrainLaws {y : ℝ} (h : Low y) (m : ℕ) :
    ∀ᶠ ε : ℝ in 𝓝 0, (∀ n i, tangentAt (lowTrain y ε m) n i) ∧
    ∀ n i, lowRead y (lowTrain y ε m) n i =
      (m:ℂ)⁻¹ * ∑ j ∈ Finset.range m, circle (lowOffset y ε (PulseSpeed.band m j) n i) := by
  have t : ∀ᶠ ε : ℝ in 𝓝 0, ∀ j ∈ Finset.range m,
      LowTone (y+ε*PulseSpeed.band m j) (lowTone (y+ε*PulseSpeed.band m j)) := by
    apply (eventually_all_finset _).mpr
    intro j _
    have f : Tendsto (fun ε => y+ε*PulseSpeed.band m j) (𝓝 (0:ℝ)) (𝓝 y) := by
      simpa using ((tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0)).mul_const (PulseSpeed.band m j)).const_add y
    filter_upwards [f.eventually (lowToneExists h)] with ε hx
    unfold lowTone
    rw [dite_eq_left hx]
    exact hx.choose_spec
  filter_upwards [t] with ε he
  refine ⟨fun n i => stackStep _ _ _ _ _ (fun j hj => (he j (Finset.mem_range.mpr hj)).1 n i),?_⟩
  intro n i
  rw [lowRead,lowTrain,stackRead,mul_div_assoc,Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [(he j hj).2,div_eq_iff (show lowCarrierPhase y n i ≠ 0 from
    norm_ne_zero_iff.mp (by rw [lowCarrierNorm]; norm_num))]
  unfold lowCarrierPhase lowOffset
  rw [mul_left_comm, circleTimes]
  congr 2
  ring

theorem lowOffsetLimit {y : ℝ} (h : Low y) (ω : ℝ)
    (ε : ℕ → ℝ) (n : ℕ → ℕ) (i : ℕ → CubicSite) {z t : ℝ}
    (small : Tendsto ε atTop (𝓝[≠] 0))
    (space : Tendsto (fun j => ε j * (depth (i j):ℝ)) atTop (𝓝 z))
    (time : Tendsto (fun j => ε j * (n j:ℝ)) atTop (𝓝 t)) :
    Tendsto (fun j => lowOffset y (ε j) ω (n j) (i j)) atTop
      (𝓝 ((deriv lowPitch y*z - t)*ω)) := by
  have w : HasDerivAt (fun x : ℝ => y+x*ω) ω 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const ω).const_add y
  have f : HasDerivAt lowPitch (deriv lowPitch y) (y+0*ω) := by
    simpa using (lowLaw h).2.1.hasDerivAt
  have a := (hasDerivAt_iff_tendsto_slope_zero.mp (f.comp 0 w)).comp small
  rw [show (deriv lowPitch y*z - t)*ω = z*(deriv lowPitch y*ω)-t*ω by ring]
  apply ((space.mul a).sub (time.mul_const ω)).congr'
  filter_upwards [small.eventually self_mem_nhdsWithin] with j hj
  have hj' : ε j ≠ 0 := hj
  simp only [lowOffset,Function.comp_apply,zero_add,zero_mul,add_zero,smul_eq_mul]
  field_simp

theorem lowTranslation {y : ℝ} (h : Low y) (m : ℕ)
    (ε : ℕ → ℝ) (n : ℕ → ℕ) (i : ℕ → CubicSite) {z t : ℝ}
    (small : Tendsto ε atTop (𝓝[≠] 0))
    (space : Tendsto (fun j => ε j * (depth (i j):ℝ)) atTop (𝓝 z))
    (time : Tendsto (fun j => ε j * (n j:ℝ)) atTop (𝓝 t)) :
    Tendsto (fun j => lowRead y (lowTrain y (ε j) m) (n j) (i j)) atTop
      (𝓝 (shape m (deriv lowPitch y*z - t))) := by
  have c : Continuous circle := by unfold circle; simp only [Complex.mk_eq_add_mul_I]; fun_prop
  have f := tendsto_finsetSum (Finset.range m) fun k _ =>
    c.continuousAt.tendsto.comp (lowOffsetLimit h (PulseSpeed.band m k) ε n i small space time)
  apply (f.const_mul (m:ℂ)⁻¹).congr'
  filter_upwards [(small.mono_right nhdsWithin_le_nhds).eventually (lowTrainLaws h m)]
    with j hj using (hj.2 (n j) (i j)).symm


end LightDeflection.PulseComparison
