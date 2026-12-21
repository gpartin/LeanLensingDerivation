import LightDeflection.PulseBranch
noncomputable section
namespace LightDeflection.PulseSpeed
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes

set_option maxHeartbeats 900000

def blend (c : ℂ) (X Y : History) : History := fun n =>
  ⟨fun i => ![c*(X n).psi i 0+(Y n).psi i 0,0,0],
   fun i => ![c*(X n).chi i 0+(Y n).chi i 0,0,0]⟩

theorem blendStep (c : ℂ) {X Y : History} {n : ℕ} {i : CubicSite}
    (x : tangentAt X n i) (y : tangentAt Y n i) : tangentAt (blend c X Y) n i := by
  have z (f g : CubicSite → ℂ) : LeanMetric.lap grid (fun j => c*f j+g j) i =
      c*LeanMetric.lap grid f i+LeanMetric.lap grid g i := by
    unfold LeanMetric.lap
    rw [← mul_assoc, mul_comm c 2,mul_assoc,← mul_add]
    congr 1
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intros; ring
  have w (r p u v f g : CubicSite → ℂ) :
      area r p (fun j => c*u j + f j) (fun j => c*v j + g j) =
      fun j => c*area r p u v j + area r p f g j := by
    funext j; unfold area; ring
  simp only [tangentAt,blend,LeanMetric.step,LeanMetric.tangent,fields,Matrix.cons_val_zero,w,z]
    at x y ⊢
  constructor
  · linear_combination c*x.1+y.1
  · linear_combination c*x.2+y.2

def stack (c : ℂ) (X : ℕ → History) : ℕ → History
  | 0 => fun _ => ⟨0,0⟩
  | m+1 => blend c (X m) (stack c X m)

theorem stackStep (c : ℂ) (X : ℕ → History) (m n : ℕ) (i : CubicSite)
    (h : ∀ j < m, tangentAt (X j) n i) : tangentAt (stack c X m) n i := by
  induction m with
  | zero => simp [stack,tangentAt,LeanMetric.step,LeanMetric.tangent,fields,LeanMetric.lap,area]
  | succ m ih => exact blendStep c (h m (by omega)) (ih fun j hj => h j (by omega))

theorem stackRead (c : ℂ) (X : ℕ → History) (m n : ℕ) (i : CubicSite) :
    (stack c X m n).chi i 0 = c * ∑ j ∈ Finset.range m, (X j n).chi i 0 := by
  induction m with
  | zero => simp [stack]
  | succ m ih => simp [stack,blend,ih,Finset.sum_range_succ,mul_add,add_comm]

theorem circleTimes (x y : ℝ) : circle x * circle y = circle (x+y) := by
  apply Complex.ext <;> simp [circle,Real.cos_add,Real.sin_add]
  ring

theorem circlePow (x : ℝ) (n : ℕ) : (circle x)^n = circle (n*x) := by
  induction n with
  | zero => simp [circle,Complex.ext_iff]
  | succ n h => rw [pow_succ,h,circleTimes]; congr 1; push_cast; ring

theorem circleNorm (x : ℝ) : ‖circle x‖ = 1 := by
  have h := norm_unit (unit_circle x)
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (circle x)]

def Tone (x : ℝ) (q : History) :=
  (∀ n i, tangentAt q n i) ∧ ∀ n i, (q n).chi i 0 =
    alpha^n * circle ((depth i:ℝ)*pitch x - n*x)

theorem toneExists {y : ℝ} (h : High y) : ∀ᶠ x in 𝓝 y, ∃ q, Tone x q := by
  obtain ⟨k,f,r⟩ := branchLaw h
  filter_upwards [r,f.continuousAt.eventually (Ioo_mem_nhds
    (show 0 < pitch y by rw [k]; positivity) (show pitch y < Real.pi by rw [k]; linarith [Real.pi_pos])),
    Ioo_mem_nhds (show 0 < y by linarith [h.1,Real.pi_pos]) h.2.1] with x d px hx
  obtain ⟨l,u⟩ := diagonalBand px.1 px.2
  obtain ⟨U,V,hu,_,p⟩ := planeExists l u (visibleNegative l u hx.1 hx.2 d)
  let X := Modes.plane (pitch x) (circle (-x)) U V
  refine ⟨blend U⁻¹ X (stack 0 (fun _ => X) 0), fun n i =>
    blendStep _ (p n i) (stackStep _ _ _ _ _ (by intros; omega)),?_⟩
  intro n i
  have eq : LeanDirac.latticePhase (Wave.scale (pitch x) Modes.ray) i = (depth i:ℝ)*pitch x := by
    simp [LeanDirac.latticePhase,Wave.scale,Modes.ray,LightDeflection.Dynamic.direction,
      Fin.sum_univ_three,depth]
    ring
  have w : profile (pitch x) i = circle ((depth i:ℝ)*pitch x) := by
    rw [profile,eq]
    simp [Wave.carrier,mode,exampleLaunch,Wave.profile,Wave.tangent,circle]
  simp only [blend,stack,X,Modes.plane,Matrix.cons_val_zero,Pi.zero_apply,add_zero,w,mul_pow,circlePow]
  rw [show (depth i:ℝ)*pitch x - n*x = (n:ℝ)*(-x)+(depth i:ℝ)*pitch x by ring,← circleTimes]
  field_simp

open scoped Classical

def tone (x : ℝ) : History :=
  if h : ∃ q, Tone x q then h.choose else fun _ => ⟨0,0⟩

def band (m j : ℕ) : ℝ := j / (m:ℝ)
def train (y ε : ℝ) (m : ℕ) :=
  stack (m:ℂ)⁻¹ (fun j => tone (y + ε*band m j)) m

def shape (m : ℕ) (s : ℝ) : ℂ := (m:ℂ)⁻¹ * ∑ j ∈ Finset.range m, circle (s*band m j)
def carrierPhase (y : ℝ) (n : ℕ) (i : CubicSite) :=
  alpha^n * circle ((depth i:ℝ)*pitch y - n*y)
def read (y : ℝ) (q : History) (n : ℕ) (i : CubicSite) :=
  (q n).chi i 0 / carrierPhase y n i
def offset (y ε ω : ℝ) (n : ℕ) (i : CubicSite) :=
  (depth i:ℝ)*(pitch (y+ε*ω)-pitch y) - n*ε*ω

theorem carrierNorm (y : ℝ) (n : ℕ) (i : CubicSite) : ‖carrierPhase y n i‖ = 1 := by
  have h := norm_unit reference_rotors.1
  rw [Complex.normSq_eq_norm_sq] at h
  have v : ‖alpha‖ = 1 := by nlinarith [norm_nonneg alpha]
  simp [carrierPhase,norm_pow,v,circleNorm]

theorem trainLaws {y : ℝ} (h : High y) (m : ℕ) :
    ∀ᶠ ε : ℝ in 𝓝 0, (∀ n i, tangentAt (train y ε m) n i) ∧
    ∀ n i, read y (train y ε m) n i =
      (m:ℂ)⁻¹ * ∑ j ∈ Finset.range m, circle (offset y ε (band m j) n i) := by
  have t : ∀ᶠ ε : ℝ in 𝓝 0, ∀ j ∈ Finset.range m,
      Tone (y+ε*band m j) (tone (y+ε*band m j)) := by
    apply (eventually_all_finset _).mpr
    intro j _
    have f : Tendsto (fun ε => y+ε*band m j) (𝓝 (0:ℝ)) (𝓝 y) := by
      simpa using ((tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0)).mul_const (band m j)).const_add y
    filter_upwards [f.eventually (toneExists h)] with ε hx
    unfold tone
    rw [dite_eq_left hx]
    exact hx.choose_spec
  filter_upwards [t] with ε he
  refine ⟨fun n i => stackStep _ _ _ _ _ (fun j hj => (he j (Finset.mem_range.mpr hj)).1 n i),?_⟩
  intro n i
  rw [read,train,stackRead,mul_div_assoc,Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [(he j hj).2,div_eq_iff (show carrierPhase y n i ≠ 0 from
    norm_ne_zero_iff.mp (by rw [carrierNorm]; norm_num))]
  unfold carrierPhase offset
  rw [mul_left_comm, circleTimes]
  congr 2
  ring

theorem offsetLimit {y : ℝ} (h : High y) (ω : ℝ)
    (ε : ℕ → ℝ) (n : ℕ → ℕ) (i : ℕ → CubicSite) {z t : ℝ}
    (small : Tendsto ε atTop (𝓝[≠] 0))
    (space : Tendsto (fun j => ε j * (depth (i j):ℝ)) atTop (𝓝 z))
    (time : Tendsto (fun j => ε j * (n j:ℝ)) atTop (𝓝 t)) :
    Tendsto (fun j => offset y (ε j) ω (n j) (i j)) atTop
      (𝓝 ((deriv pitch y*z - t)*ω)) := by
  have w : HasDerivAt (fun x : ℝ => y+x*ω) ω 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const ω).const_add y
  have f : HasDerivAt pitch (deriv pitch y) (y+0*ω) := by
    simpa using (branchLaw h).2.1.hasDerivAt
  have a := (hasDerivAt_iff_tendsto_slope_zero.mp (f.comp 0 w)).comp small
  rw [show (deriv pitch y*z - t)*ω = z*(deriv pitch y*ω)-t*ω by ring]
  apply ((space.mul a).sub (time.mul_const ω)).congr'
  filter_upwards [small.eventually self_mem_nhdsWithin] with j hj
  have hj' : ε j ≠ 0 := hj
  simp only [offset,Function.comp_apply,zero_add,zero_mul,add_zero,smul_eq_mul]
  field_simp

theorem translation {y : ℝ} (h : High y) (m : ℕ)
    (ε : ℕ → ℝ) (n : ℕ → ℕ) (i : ℕ → CubicSite) {z t : ℝ}
    (small : Tendsto ε atTop (𝓝[≠] 0))
    (space : Tendsto (fun j => ε j * (depth (i j):ℝ)) atTop (𝓝 z))
    (time : Tendsto (fun j => ε j * (n j:ℝ)) atTop (𝓝 t)) :
    Tendsto (fun j => read y (train y (ε j) m) (n j) (i j)) atTop
      (𝓝 (shape m (deriv pitch y*z - t))) := by
  have c : Continuous circle := by unfold circle; simp only [Complex.mk_eq_add_mul_I]; fun_prop
  have f := tendsto_finsetSum (Finset.range m) fun k _ =>
    c.continuousAt.tendsto.comp (offsetLimit h (band m k) ε n i small space time)
  apply (f.const_mul (m:ℂ)⁻¹).congr'
  filter_upwards [(small.mono_right nhdsWithin_le_nhds).eventually (trainLaws h m)]
    with j hj using (hj.2 (n j) (i j)).symm

end LightDeflection.PulseSpeed
