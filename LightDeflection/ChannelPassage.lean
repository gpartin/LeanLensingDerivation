import LightDeflection.PopulatedFlight
noncomputable section
namespace LightDeflection.ChannelPassage
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic hiding ratio
open LightDeflection.Dynamic.Flyby hiding rotor light
open LightDeflection.Dynamic.Flyby.Modes hiding A B
open LightDeflection.PulseSpeed LightDeflection.PulseComparison LightDeflection.MaxwellReuse
open LightDeflection.BranchID (light other)
open LightDeflection.PopulatedFlight (run pulse arrival)
open scoped Topology
set_option maxHeartbeats 400000

def w := alpha * circle (-light)
def v := alpha * circle (-other)

theorem separate : w ≠ v := by
  obtain ⟨l,h⟩ := BranchID.populated
  exact (rotorNe (neg_lt_neg h.2.1) (neg_lt_neg (l.2.1.trans h.1))
    ((neg_neg_of_pos l.1).trans Real.pi_pos)).symm

/-- Two successive transverse χ readings. No assumption that only two tones exist. -/
abbrev Tap := ℂ × ℂ
def raw : Tap := (1,0)
def pass : Tap := (-v / (w-v),1 / (w-v))
def rest : Tap := (1-pass.1,-pass.2)
def applyTap (p : Tap) (x y : ℂ) := p.1*x + p.2*y

theorem select (x u : ℂ) :
    applyTap pass (x+u) (w*x+v*u) = x ∧ applyTap rest (x+u) (w*x+v*u) = u := by
  have h := sub_ne_zero.mpr separate
  simp only [applyTap,pass,rest]
  constructor <;> field_simp <;> ring

theorem reconstruct (x y : ℂ) :
    applyTap pass x y + applyTap rest x y = x := by
  unfold applyTap rest
  ring

abbrev Trace := Fin 4 → Frame
def trace (q : History) (n : ℕ) (i : CubicSite) : Trace := fun k => rowAt q (n+k.val) i
def flow (d : C19Neighbor) (p : Tap) (x : Trace) :=
  let z := fun (r s : Fin 4) t => applyTap p (x r t) (x s t)
  Carrier.flux (z 0 1 none) (z 1 2 none) (z 2 3 none)
    (z 0 1 (some d)) (z 1 2 (some d)) (z 2 3 (some d))

theorem smooth (d : C19Neighbor) (p : Tap) : Continuous (flow d p) := by
  change Continuous (fun x : Trace => flow d p x)
  simp only [flow,applyTap,Carrier.flux,dotR,Complex.normSq_eq_norm_sq]
  fun_prop

theorem scale (d : C19Neighbor) (p : Tap) (x : Trace) (c : ℂ) :
    flow d p (c • x) = ‖c‖^2 * flow d p x := by
  have l (a b : ℂ) : applyTap p (c*a) (c*b) = c * applyTap p a b := by unfold applyTap;ring
  have r (a b : ℂ) : dotR (c*a) (c*b) = ‖c‖^2 * dotR a b := by
    have u : c * star c = (‖c‖^2 : ℝ) := by rw [← Complex.normSq_eq_norm_sq];exact Complex.mul_conj c
    unfold dotR
    rw [star_mul,show c*a*(star b*star c)=c*star c*(a*star b) by ring,u]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  simp only [flow,Pi.smul_apply,smul_eq_mul,l,Carrier.flux,← mul_sub,r,map_mul,
    Complex.normSq_eq_norm_sq]
  ring

def model (x : ℂ) : Trace := fun k => x • PopulatedFlight.patternAt light k.val

theorem response (p : Tap) (d : C19Neighbor) (x : ℂ) :
    flow d p (model x) = Modes.link (-light) (-rise d) (w * applyTap p x (w*x)) := by
  let b := circle (-((-rise d:ℤ):ℝ)*(Real.pi/3))
  have a (n : ℕ) (s : Slots) : PopulatedFlight.patternAt light n s =
      w^n * circle ((riseAt s:ℝ)*(Real.pi/3)) := by
    rw [PopulatedFlight.patternAt,(lowLaw BranchID.populated.1).1,w,mul_pow,circlePow,mul_assoc,
      circleTimes]
    congr 2;ring
  have e (k : Fin 4) : model x k none = w^k.val*x := by
    have c : circle 0 = 1 := by apply Complex.ext <;> simp [circle]
    simp [model,a,riseAt,c,mul_comm]
  have f (k : Fin 4) : model x k (some d) = b*(w^k.val*x) := by
    simp [model,a,riseAt,b];ring
  have h : star w * w = 1 := rotorUnit _
  have u : alpha * circle (-light) = w := rfl
  simp only [flow,e,f,Modes.link,harmonic,u,Fin.val_zero,Fin.val_one,
    show (2:Fin 4).val = 2 from rfl,show (3:Fin 4).val = 3 from rfl]
  change _ = Carrier.flux (star w * (w * _)) _ _ (star w * (b * (w * _))) _ _
  rw [← mul_assoc (star w) w,h,one_mul,mul_left_comm (star w) b,← mul_assoc (star w) w,h,one_mul]
  unfold applyTap
  congr 1 <;> ring

theorem forward (d : C19Neighbor) (l : 1 ≤ -rise d) (u : -rise d ≤ 2) (x : ℂ) :
    flow d pass (model x) = flow d raw (model x) ∧ flow d rest (model x) = 0 ∧
    0 ≤ flow d raw (model x) ∧ (x ≠ 0 → 0 < flow d raw (model x)) := by
  have q := select x 0
  simp only [mul_zero,add_zero] at q
  have a : applyTap raw x (w*x) = x := by simp [raw,applyTap]
  rw [response,response,response,q.1,q.2,a,mul_zero]
  have t : Modes.link (-light) (-rise d) 0 = 0 := by simp [Modes.link,harmonicFlux]
  have j : x ≠ 0 → 0 < Modes.link (-light) (-rise d) (w*x) := by
    intro nz
    have e : w ≠ 0 := by
      intro g
      have c : star w*w = 1 := rotorUnit _
      simp [g] at c
    have y : Low light := BranchID.populated.1
    have hi : light < Real.pi := by linarith [y.2.1,Real.pi_pos]
    exact (oriented _ l u (mul_ne_zero e nz)).1.mpr (negativeBranch
      (visibleNegative (L:=22) (by norm_num) (by norm_num) y.1 hi y.2.2)
      (neg_lt_neg hi) (neg_neg_of_pos y.1))
  refine ⟨rfl,t,?_,j⟩
  by_cases g : x = 0
  · simp [g,t]
  exact (j g).le

abbrev Rates := Tap → ℝ
def readAt (q : History) (d : C19Neighbor) (n : ℕ) (i : CubicSite) : Rates :=
  fun p => flow d p (trace q n i)
def profileAt (m : ℕ) (d : C19Neighbor) (s : ℝ) : Rates :=
  fun p => flow d p (model (PulseSpeed.shape m s))

theorem localFlow (m : ℕ) (d : C19Neighbor) (ε : ℕ → ℝ) (n : ℕ → ℕ) (i : ℕ → CubicSite)
    {z t : ℝ} (small : Tendsto ε atTop (𝓝[≠] 0))
    (space : Tendsto (fun j => ε j * (depth (i j):ℝ)) atTop (𝓝 z))
    (time : Tendsto (fun j => ε j * (n j:ℝ)) atTop (𝓝 t)) :
    Tendsto (fun j => readAt (lowTrain light (ε j) m) d (n j) (i j)) atTop
      (𝓝 (profileAt m d (arrival z - t))) := by
  have h : Tendsto (fun j => (lowCarrierPhase light (n j) (i j))⁻¹ •
        trace (lowTrain light (ε j) m) (n j) (i j)) atTop
        (𝓝 (model (PulseSpeed.shape m (arrival z - t)))) :=
    tendsto_pi_nhds.mpr fun k => PopulatedFlight.localLimit BranchID.populated.1 m k.val
      ε n i small space time
  apply tendsto_pi_nhds.mpr
  intro p
  have f := ((smooth d p).tendsto _).comp h
  simp only [Function.comp_def,scale,norm_inv,lowCarrierNorm,inv_one,one_pow,one_mul] at f
  exact f

def normalized (q : History) (a : ℝ) (d : C19Neighbor) (n : ℕ) (i : CubicSite) : Rates :=
  fun p => readAt q d n i p / a^2

theorem weak {q : History} (h : ∀ n i, tangentAt q n i) (n : ℕ) (i : CubicSite) (d : C19Neighbor)
    {F : Patch} (cover : patchFor i (n+3) ⊆ F) :
    Tendsto (fun a : ℝ => normalized (shot (mask F q) a) a d n i) (𝓝[≠] 0)
      (𝓝 (readAt q d n i)) := by
  have g : Tendsto (fun a : ℝ => (a:ℂ)⁻¹ • trace (shot (mask F q) a) n i)
      (𝓝[≠] 0) (𝓝 (trace q n i)) := by
    apply tendsto_pi_nhds.mpr
    intro k
    apply weakFrame h (n+k.val) i
    intro l hl
    obtain ⟨r,x,y⟩ := Finset.mem_biUnion.mp hl
    exact cover (Finset.mem_biUnion.mpr ⟨r,x,reachMono _ (by omega : n+k.val ≤ n+3) y⟩)
  apply tendsto_pi_nhds.mpr
  intro p
  have f := ((smooth d p).tendsto _).comp g
  simp only [Function.comp_def,scale,norm_inv,Complex.norm_real,Real.norm_eq_abs,inv_pow,sq_abs] at f
  simp only [normalized,div_eq_inv_mul]
  exact f

theorem source (J : CubicSite) (q : History) (a : ℝ) (n : ℕ) (i : CubicSite) (d : C19Neighbor) :
    Tendsto (fun σ => normalized (run J q a σ) a d n i) (𝓝 0)
      (𝓝 (normalized (shot q a) a d n i)) := by
  rw [← PopulatedFlight.control J q a]
  have g : Tendsto (fun σ => trace (run J q a σ) n i) (𝓝 0)
      (𝓝 (trace (run J q a 0) n i)) :=
    tendsto_pi_nhds.mpr fun k => tendsto_pi_nhds.mpr fun l =>
      ((PopulatedFlight.native J q a (n+k.val)).1 (loc i l) 0).continuousAt
  exact tendsto_pi_nhds.mpr fun p => (((smooth d p).tendsto _).comp g).div_const _

theorem nonzeroPair {m : ℕ} (hm : 0 < m) {H : ℝ} (hH : circle H ≠ 1) (s : ℝ) :
    PulseSpeed.shape m s ≠ 0 ∨ PulseSpeed.shape m (s-H) ≠ 0 := by
  have c (x : ℝ) (e : PulseSpeed.shape m x = 0) : circle x = 1 := by
    have v := shapeIdentity hm x
    rw [e,norm_zero,zero_mul] at v
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    rw [chord,← v,mul_zero]
  by_contra! k
  have p := circleTimes (s-H) H
  rw [sub_add_cancel,c _ k.1,c _ k.2,one_mul] at p
  exact hH p

/-- Pair a time with its partner in the second half. The finite train may
    vanish at either one, but cannot vanish at both for the indicated H. -/
theorem profilePair {m : ℕ} (hm : 0 < m) {H : ℝ} (hH : circle H ≠ 1) (s : ℝ)
    (d : C19Neighbor) (l : 1 ≤ -rise d) (u : -rise d ≤ 2) :
    let q := profileAt m d s + profileAt m d (s-H)
    0 < q raw ∧ q pass = q raw ∧ q rest = 0 := by
  obtain ⟨a,b,c,e⟩ := forward d l u (PulseSpeed.shape m s)
  obtain ⟨f,g,h,k⟩ := forward d l u (PulseSpeed.shape m (s-H))
  simp only [Pi.add_apply,profileAt,a,b,f,g,add_zero,and_true]
  rcases nonzeroPair hm hH s with r|r
  · exact add_pos_of_pos_of_nonneg (e r) h
  · exact add_pos_of_nonneg_of_pos c (k r)

/-- Compare actual signed currents. Rest is an algebraic remainder. It is
    not assumed orthogonal to the passed field. -/
def Good (η : ℝ) (p q : Rates) :=
  0 < p raw ∧ 0 < q raw ∧ 0 < p pass ∧ 0 < q pass ∧
  |q pass - p raw| < η * p raw ∧ |q raw - q pass| < η * p raw ∧
  |q rest| < η * p raw ∧ |q pass - p pass| < η * p raw

theorem goodOpen (η : ℝ) : IsOpen {x : Rates × Rates | Good η x.1 x.2} := by
  simp only [Good,Set.ofPred_and]
  repeat' apply IsOpen.inter
  all_goals apply isOpen_lt <;> fun_prop

theorem goodLimit {η : ℝ} (h : 0 < η) {q : Rates}
    (e : 0 < q raw ∧ q pass = q raw ∧ q rest = 0) : Good η q q := by
  simp [Good,e.2.1,e.2.2,e.1,mul_pos h e.1]

theorem sumGood {η : ℝ} {ι : Type} {N : Finset ι} (ne : N.Nonempty) {p q : ι → Rates}
    (h : ∀ n ∈ N, Good η (p n) (q n)) :
    Good η (∑ n ∈ N, p n) (∑ n ∈ N, q n) := by
  have bound (f : ι → ℝ) (l : ∀ n ∈ N, |f n| < η * p n raw) :
      |∑ n ∈ N, f n| < η * ∑ n ∈ N, p n raw := by
    rw [Finset.mul_sum]
    exact lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_lt_sum_of_nonempty ne l)
  simp only [Good,Finset.sum_apply,← Finset.sum_sub_distrib]
  exact ⟨Finset.sum_pos (fun n u => (h n u).1) ne,
    Finset.sum_pos (fun n u => (h n u).2.1) ne,
    Finset.sum_pos (fun n u => (h n u).2.2.1) ne,
    Finset.sum_pos (fun n u => (h n u).2.2.2.1) ne,
    bound _ (fun n u => (h n u).2.2.2.2.1),
    bound _ (fun n u => (h n u).2.2.2.2.2.1),
    bound _ (fun n u => (h n u).2.2.2.2.2.2.1),
    bound _ (fun n u => (h n u).2.2.2.2.2.2.2)⟩

/-- From convergence along every convergent choice of observation time
    to uniform control of all updates in a fixed macroscopic window. -/
theorem allUpdates (W : ℕ → ℕ) {H : ℝ}
    (h : Tendsto (fun j => mesh j * (W j:ℝ)) atTop (𝓝 H))
    (P : ℕ → ℕ → Prop)
    (g : ∀ (r n : ℕ → ℕ) (t : ℝ), Tendsto r atTop atTop →
      Tendsto (fun j => mesh (r j) * (n j:ℝ)) atTop (𝓝 t) →
      ∀ᶠ j in atTop, P (r j) (n j)) :
    ∀ᶠ j in atTop, ∀ n ∈ Finset.range (W j), P j n := by
  by_contra u
  have b : ∀ k : ℕ, ∃ j, k ≤ j ∧ ∃ n, n < W j ∧ ¬ P j n := by
    intro k
    obtain ⟨j,hj,y⟩ := frequently_atTop.mp (not_eventually.mp u) k
    simp only [not_forall,Finset.mem_range,exists_prop] at y
    exact ⟨j,hj,y⟩
  choose r hr n hn bad using b
  have tr : Tendsto r atTop atTop := tendsto_atTop_mono hr tendsto_id
  obtain ⟨K,hK⟩ := eventually_atTop.1 ((h.comp tr).eventually
    (gt_mem_nhds (show H < H+1 by linarith)))
  let x := fun k => mesh (r (k+K)) * (n (k+K):ℝ)
  have bx (k) : x k ∈ Set.Icc 0 (H+1) := by
    have p : 0 ≤ mesh (r (k+K)) := by unfold mesh; positivity
    exact ⟨mul_nonneg p (by positivity),le_trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (hn (k+K)).le) p) (hK (k+K) (by omega)).le⟩
  obtain ⟨t,_,φ,hφ,c⟩ := isCompact_Icc.tendsto_subseq bx
  have v := g (fun k => r (φ k+K)) (fun k => n (φ k+K)) t
    (tr.comp (tendsto_atTop_mono (fun k => Nat.le_add_right (φ k) K) hφ.tendsto_atTop)) c
  obtain ⟨k,y⟩ := v.exists
  exact bad _ y

structure Station (δ : ℝ) where
  i : ℕ → CubicSite
  start : ℕ → ℕ
  z : ℝ
  space : Tendsto (fun j => mesh j * (depth (i j):ℝ)) atTop (𝓝 z)
  time : Tendsto (fun j => mesh j * (start j:ℝ)) atTop (𝓝 (arrival z - δ))

variable {δ : ℝ}

def pair (S : Station δ) (W : ℕ → ℕ) (d : C19Neighbor) (j n : ℕ) (q : History) :=
  readAt q d (S.start j+n) (S.i j) + readAt q d (S.start j+(n+W j)) (S.i j)

theorem pairLimit (S : Station δ) (W : ℕ → ℕ) {H : ℝ}
    (width : Tendsto (fun j => mesh j * (W j:ℝ)) atTop (𝓝 H))
    (m : ℕ) (d : C19Neighbor) (r n : ℕ → ℕ) (t : ℝ) (tr : Tendsto r atTop atTop)
    (tn : Tendsto (fun j => mesh (r j) * (n j:ℝ)) atTop (𝓝 t)) :
    Tendsto (fun j => pair S W d (r j) (n j) (lowTrain light (mesh (r j)) m)) atTop
      (𝓝 (profileAt m d (δ-t) + profileAt m d (δ-t-H))) := by
  have p : Tendsto (fun j => mesh (r j) * ((S.start (r j)+n j:ℕ):ℝ)) atTop
      (𝓝 (arrival S.z-δ+t)) := by
    simpa [mul_add,Function.comp_def] using (S.time.comp tr).add tn
  have l : Tendsto (fun j => mesh (r j) * ((S.start (r j)+(n j+W (r j)):ℕ):ℝ)) atTop
      (𝓝 (arrival S.z-δ+t+H)) := by
    simpa [mul_add,Function.comp_def,add_assoc] using p.add (width.comp tr)
  have b := (localFlow m d _ _ _ (meshSmall.comp tr) (S.space.comp tr) p).add
    (localFlow m d _ _ _ (meshSmall.comp tr) (S.space.comp tr) l)
  rw [show arrival S.z-(arrival S.z-δ+t) = δ-t by ring,
    show arrival S.z-(arrival S.z-δ+t+H) = δ-t-H by ring] at b
  exact b

/-- Full contiguous record. Every update appears once, with its original sign. -/
def total (S : Station δ) (W : ℕ → ℕ) (d : C19Neighbor) (j : ℕ) (q : History) : Rates :=
  ∑ n ∈ Finset.range (W j+W j), readAt q d (S.start j+n) (S.i j)

def current (S : Station δ) (W : ℕ → ℕ) (d : C19Neighbor) (j : ℕ) (q : History) (a : ℝ) : Rates :=
  ∑ n ∈ Finset.range (W j+W j), normalized q a d (S.start j+n) (S.i j)

theorem allTimes (S : Station δ) (W : ℕ → ℕ) (d : C19Neighbor) (j : ℕ) (q : History) :
    total S W d j q = ∑ n ∈ Finset.range (W j), pair S W d j n q := by
  simp only [total,Finset.sum_range_add,pair,Finset.sum_add_distrib,add_comm (W j)]

def cover (S : Station δ) (W : ℕ → ℕ) (j : ℕ) :=
  patchFor (S.i j) (S.start j+(W j+W j)+3)

theorem weakTotal (S : Station δ) (W : ℕ → ℕ) (d : C19Neighbor) (j : ℕ)
    {q : History} (h : ∀ n i, tangentAt q n i) {F : Patch} (c : cover S W j ⊆ F) :
    Tendsto (fun a : ℝ => current S W d j (shot (mask F q) a) a) (𝓝[≠] 0)
      (𝓝 (total S W d j q)) := by
  apply tendsto_finsetSum
  intro n hn
  have b := Finset.mem_range.mp hn
  apply weak h
  intro x hx
  obtain ⟨l,u,g⟩ := Finset.mem_biUnion.mp hx
  exact c (Finset.mem_biUnion.mpr ⟨l,u,reachMono _ (by omega :
    S.start j+n+3 ≤ S.start j+(W j+W j)+3) g⟩)

theorem sourceTotal (S : Station δ) (W : ℕ → ℕ) (d : C19Neighbor) (j : ℕ)
    (J : CubicSite) (q : History) (a : ℝ) :
    Tendsto (fun σ => current S W d j (run J q a σ) a) (𝓝 0)
      (𝓝 (current S W d j (shot q a) a)) := by
  apply tendsto_finsetSum
  exact fun n _ => source J q a _ _ _

/-- The same mask, amplitude, dent and freely evolving history at both stations. -/
theorem transmission (S T : Station δ) (W : ℕ → ℕ) {H : ℝ}
    (width : Tendsto (fun j => mesh j * (W j:ℝ)) atTop (𝓝 H))
    (pos : 0 < H) (sep : circle H ≠ 1) {m : ℕ} (hm : 0 < m) (d : C19Neighbor)
    (l : 1 ≤ -rise d) (u : -rise d ≤ 2) (J : ℕ → CubicSite) (F : ℕ → Patch)
    (A : ∀ j, cover S W j ⊆ F j) (B : ∀ j, cover T W j ⊆ F j)
    {η : ℝ} (tol : 0 < η) :
    ∀ᶠ j in atTop, ∀ᶠ a : ℝ in 𝓝[≠] 0, ∀ᶠ σ : ℝ in 𝓝 0,
      let q := run (J j) (pulse (F j) j m) a σ
      Good η (current S W d j q a) (current T W d j q a) := by
  have h := allUpdates W width (fun j n =>
      Good η (pair S W d j n (lowTrain light (mesh j) m))
        (pair T W d j n (lowTrain light (mesh j) m))) (by
    intro r n t tr tn
    exact ((pairLimit S W width m d r n t tr tn).prodMk_nhds
      (pairLimit T W width m d r n t tr tn)).eventually
        ((goodOpen η).mem_nhds (goodLimit tol (profilePair hm sep (δ-t) d l u))))
  filter_upwards [h,width.eventually (lt_mem_nhds pos),
    (meshSmall.mono_right nhdsWithin_le_nhds).eventually (lowTrainLaws BranchID.populated.1 m)]
      with j hj hj' law
  have Wp : 0 < W j := by
    by_contra! e
    simp [Nat.eq_zero_of_le_zero e] at hj'
  have g : Good η (total S W d j (lowTrain light (mesh j) m))
      (total T W d j (lowTrain light (mesh j) m)) := by
    rw [allTimes,allTimes]
    exact sumGood (Finset.nonempty_range_iff.mpr Wp.ne') hj
  have v1 := (weakTotal S W d j law.1 (A j)).prodMk_nhds (weakTotal T W d j law.1 (B j))
  filter_upwards [v1.eventually ((goodOpen η).mem_nhds g)] with a ha
  exact ((sourceTotal S W d j (J j) (pulse (F j) j m) a).prodMk_nhds
    (sourceTotal T W d j (J j) (pulse (F j) j m) a)).eventually ((goodOpen η).mem_nhds ha)

theorem fraction {η : ℝ} {p q : Rates} (h : Good η p q) :
    1 - η < q pass / p raw ∧ q pass / p raw < 1 + η ∧
    |q rest / p raw| < η ∧ |(q raw - q pass) / p raw| < η := by
  obtain ⟨x,_,_,_,g,b,c,_⟩ := h
  rw [lt_div_iff₀ x,div_lt_iff₀ x,abs_div,abs_div,abs_of_pos x,div_lt_iff₀ x,div_lt_iff₀ x]
  obtain ⟨l,u⟩ := abs_lt.mp g
  exact ⟨by linarith,by linarith,c,b⟩

/-- A station at scaled depth z, displaced sideways by k lattice diagonals. -/
def station (z : ℝ) (hz : 0 ≤ z) (ht : 0 ≤ arrival z - δ) (k : ℤ) : Station δ where
  i j := siteAt z j + ![0,k,-k]
  start := PulseSpeed.sample (arrival z - δ)
  z := z
  space := by
    have e (j : ℕ) : depth (siteAt z j + ![0,k,-k]) = depth (siteAt z j) := by simp [depth]; ring
    simp only [e]
    exact siteLimit hz
  time := sampleLimit ht

/-- Same lateral aperture at each depth, with a single common launch mask. -/
structure Screen (δ : ℝ) where
  z : ℝ
  hz : 0 ≤ z
  ht : 0 ≤ arrival z - δ

def lane (s : Screen δ) (k : ℤ) := station s.z s.hz s.ht k
def aperture (s : Screen δ) (K : Finset ℤ) (W : ℕ → ℕ) (j : ℕ) :=
  K.biUnion fun k => cover (lane s k) W j

structure Shot where
  J : CubicSite
  F : Patch
  j : ℕ
  m : ℕ
  a : ℝ
  d : C19Neighbor
  width : ℕ

def signal (r : Shot) (σ : ℝ) := run r.J (pulse r.F r.j r.m) r.a σ
def onLane (r : Shot) (s : Screen δ) (k : ℤ) (σ : ℝ) : Rates :=
  current (lane s k) (fun _ => r.width) r.d r.j (signal r σ) r.a

def bank (r : Shot) (s : Screen δ) (K : Finset ℤ) (σ : ℝ) : Rates :=
  ∑ k ∈ K, onLane r s k σ

theorem across (S T : Screen δ) (K : Finset ℤ) (ne : K.Nonempty) (W : ℕ → ℕ) {H : ℝ}
    (width : Tendsto (fun j => mesh j * (W j:ℝ)) atTop (𝓝 H))
    (pos : 0 < H) (sep : circle H ≠ 1) {m : ℕ} (hm : 0 < m) (d : C19Neighbor)
    (l : 1 ≤ -rise d) (u : -rise d ≤ 2) (J : ℕ → CubicSite) (F : ℕ → Patch)
    (A : ∀ j, aperture S K W j ⊆ F j) (B : ∀ j, aperture T K W j ⊆ F j)
    {η : ℝ} (tol : 0 < η) :
    ∀ᶠ j in atTop, ∀ᶠ a : ℝ in 𝓝[≠] 0, ∀ᶠ σ : ℝ in 𝓝 0,
      let r : Shot := ⟨J j,F j,j,m,a,d,W j⟩
      Good η (bank r S K σ) (bank r T K σ) := by
  have h (k : ℤ) (hk : k ∈ K) :=
    transmission (lane S k) (lane T k) W width pos sep hm d l u J F
      (fun j _ h => A j (Finset.mem_biUnion.mpr ⟨k,hk,h⟩))
      (fun j _ h => B j (Finset.mem_biUnion.mpr ⟨k,hk,h⟩)) tol
  filter_upwards [(eventually_all_finset K).mpr h] with j x
  filter_upwards [(eventually_all_finset K).mpr x] with a y
  filter_upwards [(eventually_all_finset K).mpr y] with σ g
  exact sumGood ne g

/-- Run the identical receiver on the fields and on their native source derivatives. -/
def picked (q : History) : Modes.Field := fun n i =>
  applyTap pass ((q n).chi i 0) ((q (n+1)).chi i 0)

def tangent (r : Shot) := picked (PopulatedFlight.variation r.J (pulse r.F r.j r.m) r.a)

theorem pickedRate (r : Shot) (n : ℕ) (i : CubicSite) :
    HasDerivAt (fun σ => picked (signal r σ) n i) (tangent r n i) 0 := by
  have h := PopulatedFlight.native r.J (pulse r.F r.j r.m) r.a
  exact (((h n).1 i 0).const_mul pass.1).fun_add (((h (n+1)).1 i 0).const_mul pass.2)

def stepRate (r : Shot) (n : ℕ) (i : CubicSite) :=
  let L := OpticalReflection.link (picked (signal r 0)) (tangent r)
  (L n i (nb i r.d) + L (n+1) i (nb i r.d)) / r.a^2

theorem stepLaw (r : Shot) (n : ℕ) (i : CubicSite) :
    HasDerivAt (fun σ => normalized (signal r σ) r.a r.d n i pass) (stepRate r n i) 0 := by
  have h := OpticalReflection.linkSlope (f:=fun σ => picked (signal r σ)) (g:=tangent r) (pickedRate r)
  have m := ((h n i (nb i r.d)).fun_add (h (n+1) i (nb i r.d))).div_const (r.a^2)
  simp only [normalized,readAt,flow,squareCurrent]
  exact m

variable (r : Shot) (K : Finset ℤ)

def measure (s : Screen δ) (f : ℤ → ℝ) (σ : ℝ) :=
  ∑ k ∈ K, f k * onLane r s k σ pass

def kick (s : Screen δ) (f : ℤ → ℝ) :=
  ∑ k ∈ K, f k * ∑ n ∈ Finset.range (r.width+r.width),
    stepRate r ((lane s k).start r.j+n) ((lane s k).i r.j)

theorem measureRate (s : Screen δ) (f : ℤ → ℝ) :
    HasDerivAt (measure r K s f) (kick r K s f) 0 := by
  unfold measure kick
  apply HasDerivAt.fun_sum
  intro k _
  apply HasDerivAt.const_mul
  simp only [onLane,current,Finset.sum_apply]
  apply HasDerivAt.fun_sum
  intro n _
  exact stepLaw r _ _

def offsetAt (s : Screen δ) (k : ℤ) := Flyby.offset 0 ((lane s k).i r.j) r.d
def center (s : Screen δ) (σ : ℝ) :=
  measure r K s (offsetAt r s) σ / measure r K s 1 σ

def drift (s : Screen δ) :=
  let E := measure r K s 1 0
  let M := measure r K s (offsetAt r s) 0
  (kick r K s (offsetAt r s) * E - M * kick r K s 1) / E^2

theorem centerRate (s : Screen δ) (h : 0 < bank r s K 0 pass) :
    HasDerivAt (center r K s) (drift r K s) 0 := by
  have m : measure r K s 1 0 = bank r s K 0 pass := by simp [measure,bank,Finset.sum_apply]
  exact (measureRate r K s (offsetAt r s)).div (measureRate r K s 1) (by rw [m];exact h.ne')

def gap (a b : Screen δ) := Flyby.separation (depth (siteAt a.z r.j)) (depth (siteAt b.z r.j))
def slope (a b : Screen δ) (σ : ℝ) := (center r K b σ - center r K a σ) / gap r a b
def angle (a b : Screen δ) (σ : ℝ) := Real.arctan (slope r K a b σ)
def responseAt (a b : Screen δ) :=
  1 / (1 + slope r K a b 0 ^ 2) * ((drift r K b - drift r K a) / gap r a b)

theorem directionRate {a b : Screen δ} (x : 0 < bank r a K 0 pass) (y : 0 < bank r b K 0 pass) :
    HasDerivAt (angle r K a b) (responseAt r K a b) 0 :=
  (Real.hasDerivAt_arctan _).comp 0
    (((centerRate r K b y).sub (centerRate r K a x)).div_const (gap r a b))

def turn (a b c e : Screen δ) (σ : ℝ) :=
  (angle r K a b σ - angle r K c e σ) - (angle r K a b 0 - angle r K c e 0)

theorem turnRate {a b c e : Screen δ}
    (ha : 0 < bank r a K 0 pass) (hb : 0 < bank r b K 0 pass)
    (hc : 0 < bank r c K 0 pass) (he : 0 < bank r e K 0 pass) :
    HasDerivAt (turn r K a b c e) (responseAt r K a b - responseAt r K c e) 0 :=
  ((directionRate r K ha hb).sub (directionRate r K hc he)).sub_const _

def fourMask (a b c e : Screen δ) (W : ℕ → ℕ) (j : ℕ) :=
  aperture a K W j ∪ aperture b K W j ∪ aperture c K W j ∪ aperture e K W j

/-- A single finite record. For the geometry in PopulatedFlight.matched choose
    z = 2,4,8,10, J = path impact and 0 < δ < min (arrival 2) (2*H).
    The duration 2*H is chosen before the weak-source neighborhood. -/
theorem flyby (a b c e : Screen δ) (ne : K.Nonempty) (J : ℕ → CubicSite)
    {H : ℝ} (pos : 0 < H) (sep : circle H ≠ 1) {m : ℕ} (hm : 0 < m)
    {η : ℝ} (tol : 0 < η) :
    ∀ᶠ j in atTop, ∀ᶠ x : ℝ in 𝓝[≠] 0,
      let r : Shot := ⟨J j,fourMask K a b c e (PulseSpeed.sample H) j,j,m,x,14,PulseSpeed.sample H j⟩
      HasDerivAt (turn r K a b c e) (responseAt r K a b - responseAt r K c e) 0 ∧
      ∀ᶠ σ : ℝ in 𝓝 0,
        Good η (bank r a K σ) (bank r b K σ) ∧ Good η (bank r a K σ) (bank r c K σ) ∧
        Good η (bank r a K σ) (bank r e K σ) ∧
        1 - η < bank r e K σ pass / bank r a K σ raw ∧
        bank r e K σ pass / bank r a K σ raw < 1 + η := by
  let W := PulseSpeed.sample H
  let F := fourMask K a b c e W
  have z (t : Screen δ) (ht : ∀ j, aperture t K W j ⊆ F j) :=
    across a t K ne W (sampleLimit pos.le) pos sep hm 14 (by decide) (by decide) J F
      (fun j _ q => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ q))) ht tol
  have f := z b (fun j _ q => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ q)))
  have g := z c (fun j _ q => Finset.mem_union_left _ (Finset.mem_union_right _ q))
  have h := z e (fun j _ q => Finset.mem_union_right _ q)
  filter_upwards [f,g,h] with j u v w
  filter_upwards [u,v,w] with x i k l
  have ia := i.self_of_nhds
  have ka := k.self_of_nhds
  have la := l.self_of_nhds
  refine ⟨turnRate _ _ ia.2.2.1 ia.2.2.2.1 ka.2.2.2.1 la.2.2.2.1,?_⟩
  filter_upwards [i,k,l] with σ i' k' l'
  exact ⟨i',k',l',(fraction l').1,(fraction l').2.1⟩

end LightDeflection.ChannelPassage

