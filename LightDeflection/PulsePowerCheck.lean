import LightDeflection.PulseArrival
noncomputable section
namespace LightDeflection.PulseSpeed
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes

open LightDeflection.Dynamic.Flyby.Carrier
set_option maxHeartbeats 900000

abbrev Slots := Option C19Neighbor
abbrev Frame := Slots → ℂ
def loc (i : CubicSite) : Slots → CubicSite
  | none => i
  | some d => nb i d
def rowAt (q : History) (n : ℕ) (i : CubicSite) : Frame := fun d => amp q n (loc i d)

def power (f g : Frame) :=
  337/2 * Complex.normSq (g none - f none) +
  ∑ d : C19Neighbor, c19Weight d * linkEnergy (f none) (g none) (f (some d)) (g (some d))

theorem powerScale (w : ℂ) (f g : Frame) :
    power (w • f) (w • g) = ‖w‖^2 * power f g := by
  simp only [power,linkEnergy,Pi.smul_apply,smul_eq_mul,← mul_sub,map_mul,
    Complex.normSq_eq_norm_sq]
  rw [mul_add (‖w‖^2),Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intros; ring

theorem powerLimit {ι : Type} {l : Filter ι} {f g : ι → Frame} {u v : Frame}
    (a : Tendsto f l (𝓝 u)) (b : Tendsto g l (𝓝 v)) :
    Tendsto (fun j => power (f j) (g j)) l (𝓝 (power u v)) := by
  have p := tendsto_pi_nhds.mp a
  have q := tendsto_pi_nhds.mp b
  simp only [power,linkEnergy,Complex.normSq_eq_norm_sq]
  refine (((q none).sub (p none)).norm.pow 2 |>.const_mul _).add ?_
  apply tendsto_finsetSum
  intro d _
  exact (((((p (some d)).sub (q none)).norm.pow 2).add
    (((q (some d)).sub (p none)).norm.pow 2)).div_const _).const_mul _

def riseAt : Slots → ℤ
  | none => 0
  | some d => rise d

theorem depthAt (i : CubicSite) (d : Slots) : depth (loc i d) = depth i + riseAt d := by
  cases d with
  | none => simp [loc,riseAt]
  | some d => exact stepDepth _ _

def template (y : ℝ) (r : ℕ) : Frame := fun d =>
  alpha^r * circle ((riseAt d:ℝ)*pitch y - r*y)

def gain (y : ℝ) := power (template y 0) (template y 1)

theorem gainPositive {y : ℝ} (h : High y) : 0 < gain y := by
  have a := visibleNegative (L:=22) (by norm_num) (by norm_num)
    (show 0 < y by linarith [h.1,Real.pi_pos]) h.2.1 h.2.2.2.2
  have j := negativeBranch a (neg_lt_neg h.2.1) (neg_neg_of_pos (by linarith [h.1,Real.pi_pos]))
  have u : template y 1 none ≠ template y 0 none := by
    have c : circle 0 = 1 := by apply Complex.ext <;> simp [circle]
    simp [template,riseAt,c]
    intro e
    rw [e] at j
    simp at j
  exact add_pos_of_pos_of_nonneg
    (mul_pos (by norm_num) (Complex.normSq_pos.mpr (sub_ne_zero.mpr u)))
    (Finset.sum_nonneg fun d _ => mul_nonneg (by unfold c19Weight; split <;> norm_num)
      (div_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (by norm_num)))

theorem phaseStep (y : ℝ) (r n : ℕ) (i : CubicSite) (d : Slots) :
    carrierPhase y (n+r) (loc i d) = carrierPhase y n i * template y r d := by
  unfold carrierPhase template
  rw [depthAt,pow_add,mul_mul_mul_comm (alpha^n) (circle _),circleTimes]
  congr 2
  push_cast
  ring

theorem frameLimit {y : ℝ} (h : High y) (m r : ℕ)
    (ε : ℕ → ℝ) (n : ℕ → ℕ) (i : ℕ → CubicSite) {z t : ℝ}
    (small : Tendsto ε atTop (𝓝[≠] 0))
    (space : Tendsto (fun j => ε j * (depth (i j):ℝ)) atTop (𝓝 z))
    (time : Tendsto (fun j => ε j * (n j:ℝ)) atTop (𝓝 t)) :
    Tendsto (fun j => (carrierPhase y (n j) (i j))⁻¹ • rowAt (train y (ε j) m) (n j+r) (i j))
      atTop (𝓝 (shape m (deriv pitch y*z-t) • template y r)) := by
  apply tendsto_pi_nhds.mpr
  intro d
  have v := small.mono_right nhdsWithin_le_nhds
  have s : Tendsto (fun j => ε j * (depth (loc (i j) d):ℝ)) atTop (𝓝 z) := by
    simpa [depthAt,mul_add] using space.add (v.mul_const (riseAt d:ℝ))
  have u : Tendsto (fun j => ε j * ((n j+r:ℕ):ℝ)) atTop (𝓝 t) := by
    simpa [mul_add] using time.add (v.mul_const (r:ℝ))
  apply ((translation h m ε (fun j => n j+r) (fun j => loc (i j) d) small s u).mul_const
    (template y r d)).congr'
  filter_upwards with j
  simp only [read,phaseStep,Pi.smul_apply,smul_eq_mul,rowAt,amp]
  have a : template y r d ≠ 0 := by
    have g := carrierNorm y (n j+r) (loc (i j) d)
    rw [phaseStep,norm_mul,carrierNorm,one_mul] at g
    exact norm_ne_zero_iff.mp (by rw [g]; norm_num)
  have b : carrierPhase y (n j) (i j) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [carrierNorm]; norm_num)
  field_simp

theorem energyEnvelope {y : ℝ} (h : High y) (m : ℕ)
    (ε : ℕ → ℝ) (n : ℕ → ℕ) (i : ℕ → CubicSite) {z t : ℝ}
    (small : Tendsto ε atTop (𝓝[≠] 0))
    (space : Tendsto (fun j => ε j * (depth (i j):ℝ)) atTop (𝓝 z))
    (time : Tendsto (fun j => ε j * (n j:ℝ)) atTop (𝓝 t)) :
    Tendsto (fun j => Carrier.energy (train y (ε j) m) (n j) (i j)) atTop
      (𝓝 (‖shape m (deriv pitch y*z-t)‖^2 * gain y)) := by
  have a := powerLimit (frameLimit h m 0 ε n i small space time)
    (frameLimit h m 1 ε n i small space time)
  simp only [powerScale,norm_inv,carrierNorm,inv_one,one_pow,one_mul] at a
  exact a

def patchFor (i : CubicSite) (n : ℕ) := Finset.univ.biUnion fun d => reach {loc i d} n

theorem weakFrame {q : History} (e : ∀ n i, tangentAt q n i) (n : ℕ) (i : CubicSite)
    {F : Patch} (cover : patchFor i n ⊆ F) :
    Tendsto (fun s : ℝ => (s:ℂ)⁻¹ • rowAt (shot (mask F q) s) n i)
      (𝓝[≠] 0) (𝓝 (rowAt q n i)) := by
  apply tendsto_pi_nhds.mpr
  intro d
  have c : reach {loc i d} n ⊆ F := fun _ a =>
    cover (Finset.mem_biUnion.mpr ⟨d,Finset.mem_univ _,a⟩)
  obtain ⟨g,_,v⟩ := shotLinear e n
  apply (hasDerivAt_iff_tendsto_slope_zero.mp (v (loc i d)).1).congr'
  filter_upwards with s
  simp only [rowAt,amp,Pi.smul_apply,smul_eq_mul,Complex.real_smul,Complex.ofReal_inv,
    zero_add,g,(gravityAxial 0 n (loc i d)).1,sub_zero,(inside F q s n _ c (loc i d) (by simp)).1.2]

theorem weakPower {q : History} (e : ∀ n i, tangentAt q n i) (n : ℕ) (i : CubicSite)
    {F : Patch} (cover : patchFor i (n+1) ⊆ F) :
    Tendsto (fun s : ℝ => Carrier.energy (shot (mask F q) s) n i / s^2)
      (𝓝[≠] 0) (𝓝 (Carrier.energy q n i)) := by
  have h : patchFor i n ⊆ F := by
    intro j hj
    obtain ⟨d,a,b⟩ := Finset.mem_biUnion.mp hj
    exact cover (Finset.mem_biUnion.mpr ⟨d,a,reachMono _ (Nat.le_succ n) b⟩)
  have a := powerLimit (weakFrame e n i h) (weakFrame e (n+1) i cover)
  simp only [powerScale,norm_inv,Complex.norm_real,Real.norm_eq_abs,inv_pow,sq_abs] at a
  simp only [div_eq_inv_mul]
  exact a

theorem farPower (σ : ℝ) (q : History) (s : ℝ) (n : ℕ) (i : CubicSite) :
    Tendsto (fun j => Carrier.energy (runIn (bathAt σ j) q s) n i / s^2) cofinite
      (𝓝 (Carrier.energy (shot q s) n i / s^2)) := by
  have id : shot q s = runIn bathRef q s := rfl
  rw [id]
  have a (k : ℕ) : Tendsto (fun j => rowAt (runIn (bathAt σ j) q s) k i) cofinite
      (𝓝 (rowAt (runIn bathRef q s) k i)) := by
    apply tendsto_pi_nhds.mpr
    intro d
    change Tendsto (fun j => (runIn (bathAt σ j) q s k).chi (loc i d) 0) cofinite
      (𝓝 ((runIn bathRef q s k).chi (loc i d) 0))
    exact (((runContinuous q s k).1 (loc i d) 0).continuousAt (x:=bathRef)).tendsto.comp (bathLimit σ)
  exact (powerLimit (a n) (a (n+1))).div_const _

theorem energyDetector {y : ℝ} (h : High y) (σ : ℝ)
    (ε : ℕ → ℝ) (F : ℕ → Patch) (n : ℕ → ℕ) (i : ℕ → CubicSite) {z t : ℝ}
    (small : Tendsto ε atTop (𝓝[≠] 0))
    (space : Tendsto (fun j => ε j * (depth (i j):ℝ)) atTop (𝓝 z))
    (time : Tendsto (fun j => ε j * (n j:ℝ)) atTop (𝓝 t))
    (cover : ∀ j, patchFor (i j) (n j+1) ⊆ F j)
    (V : Set ℝ) (o : IsOpen V) (v : (signal y z t)^2 * gain y ∈ V) :
    ∀ᶠ m in atTop, ∀ᶠ j in atTop, ∀ᶠ s : ℝ in 𝓝[≠] 0, ∀ᶠ b in cofinite,
      Carrier.energy (runIn (bathAt σ b) (mask (F j) (train y (ε j) m)) s) (n j) (i j) / s^2 ∈ V := by
  have k := ((localized (deriv pitch y*z-t)).pow 2).mul_const (gain y)
  filter_upwards [k.eventually (o.mem_nhds v)] with m hm
  filter_upwards [(energyEnvelope h m ε n i small space time).eventually (o.mem_nhds hm),
    (small.mono_right nhdsWithin_le_nhds).eventually (trainLaws h m)] with j hj e
  filter_upwards [(weakPower e.1 _ _ (cover j)).eventually (o.mem_nhds hj)] with s hs
  exact (farPower σ _ s (n j) (i j)).eventually (o.mem_nhds hs)

end LightDeflection.PulseSpeed
