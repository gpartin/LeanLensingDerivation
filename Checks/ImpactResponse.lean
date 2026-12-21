import LightDeflection.PopulatedFlight
import Checks.CubeBath
import LightDeflection.NativeFalloff
noncomputable section
namespace LightDeflection.ImpactResponse
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1200000

/-- Source in beam-centered coordinates. The second coordinate is the
point load. Both vary with the same strength. -/
abbrev Profile := CubicSite → ℝ × ℝ
def radial (x : Profile) (i : CubicSite) := radius 1 (x i).1
def matter (x : Profile) (i : CubicSite) := population 1 (x i).1 (x i).2
def bg (x : Profile) := rotatingLayers (1/19) K (radial x) (matter x)
def point (j : CubicSite) : Profile := fun i =>
  (c19SliceKernel (j+i),FlatClock.L c19SliceKernel (j+i))
def uniform : Profile := fun _ => (1,0)

def viewedShift (j : CubicSite) (q : Q) : Q :=
  ⟨fun i => q.psi (j+i),fun i => q.chi (j+i)⟩

theorem actual (j : CubicSite) (s : ℝ) (n : ℕ) (i : CubicSite) :
    same (bg (s • point j) n) (viewedShift j (Stage2.history s n)) i := by
  simp [same,bg,viewedShift,history,bodyHistory,rotatingLayers,radial,matter,point,
    population,radius,mul_assoc]

structure Setup where
  a : Launch
  pitch : ℝ
  A : Patch
  cut : ℤ
  sign : CubeBath.Pattern
  mask : reflected 0 A = A
  pattern : ∀ i, sign (mirror 0 i) = sign i

def run (p : Setup) (x : Profile) :=
  cross p.cut (source p.a p.pitch p.A) (fun n => CubeBath.change p.sign (bg x n))

theorem freeRun (p : Setup) (x : Profile) : Stage1.FreelyEvolves Wave.tick (run p x) :=
  free _ _ _

def net (p : Setup) (N : ℕ) (t : ℤ) (w : Flyby.Bond) (x : Profile) :=
  CubeBath.readFlux (run p x) p.A N t w

/- Generalize the scalar Variation proof to independent perturbations
of the two source coordinates on a finite causal neighborhood. -/
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
def regular (x : E → Q) :=
  (∀ i k, DifferentiableAt ℝ (fun s => (x s).chi i k) 0) ∧
  (∀ i k, DifferentiableAt ℝ (fun s => (x s).psi i k) 0)

theorem areaSmooth {x : E → Q} (h : regular x) (i : CubicSite) (k : Fin 3) :
    DifferentiableAt ℝ (fun s => W (x s) i k) 0 := by
  obtain ⟨a,b⟩ := h
  fin_cases k <;> simp [W,wedge] <;> fun_prop

theorem adjSmooth {x y : E → C3}
    (a : ∀ k, DifferentiableAt ℝ (fun s => x s k) 0)
    (b : ∀ k, DifferentiableAt ℝ (fun s => y s k) 0) (k : Fin 3) :
    DifferentiableAt ℝ (fun s => adj (x s) (y s) k) 0 := by
  fin_cases k <;> simp [adj] <;> fun_prop

theorem lapSmooth {x : E → CubicSite → C3}
    (a : ∀ i k, DifferentiableAt ℝ (fun s => x s i k) 0) (i : CubicSite) (k : Fin 3) :
    DifferentiableAt ℝ (fun s => lap (x s) i k) 0 := by
  unfold lap scalarC19Laplacian
  fun_prop

theorem densitySmooth {x : E → C3}
    (h : ∀ k, DifferentiableAt ℝ (fun s => x s k) 0) :
    DifferentiableAt ℝ (fun s => density (x s)) 0 := by
  simp only [density,Complex.normSq_apply]
  fun_prop

set_option maxHeartbeats 1200000 in
theorem nextSmooth {x y : E → Q} (h : regular x) (g : regular y) :
    regular (fun s => advance Wave.tick (x s) (y s)) := by
  have w := lapSmooth (x:=fun s => W (y s)) (areaSmooth g)
  have l := lapSmooth (x:=fun s => (y s).chi) g.1
  obtain ⟨ac,ap⟩ := h
  obtain ⟨bc,bp⟩ := g
  constructor <;> intro i k
  all_goals
    have c := densitySmooth (x:=fun s => (y s).chi i) (bc i)
    have p := densitySmooth (x:=fun s => (y s).psi i) (bp i)
  · have z := adjSmooth (x:=fun s => (y s).psi i) (y:=fun s => lap (W (y s)) i) (bp i) (w i) k
    simp only [advance,advanceRow,kickC,c3Add,c3ScaleReal]
    fun_prop
  · have z := adjSmooth (x:=fun s => (y s).chi i) (y:=fun s => lap (W (y s)) i) (bc i) (w i) k
    simp only [advance,advanceRow,kickP,c3Add,c3ScaleReal]
    fun_prop


variable (F : E → Profile) (hF : ∀ i, DifferentiableAt ℝ (fun x => F x i) 0)
  (hz : F 0 = 0)
include hF hz

theorem initSmooth (n : ℕ) : regular (fun x => bg (F x) n) := by
  have hr (i) : DifferentiableAt ℝ (fun x => radial (F x) i) 0 := by
    unfold radial radius
    fun_prop
  have hp (i) : DifferentiableAt ℝ (fun x => matter (F x) i) 0 := by
    unfold matter population radius w
    have y := (hF i).snd
    have z := (hF i).fst
    fun_prop (disch := norm_num [hz])
  have pos (i) : 0 < matter (F 0) i := by
    simpa [hz,matter,population,radius,K] using background_interior.1
  have band (i) : 0 < V2.centeredPhaseRateSq (1/19) (radial (F 0) i ^ 2+matter (F 0) i) := by
    simpa [hz,radial,matter,population,radius,K] using background_interior.2.2.2
  have pitch (i) : DifferentiableAt ℝ
      (fun s => Real.sqrt (V2.centeredPhaseRateSq (1/19) (radial (F s) i ^2+matter (F s) i))) 0 := by
    have dh : DifferentiableAt ℝ
        (fun s => V2.centeredPhaseRateSq (1/19) (radial (F s) i ^2+matter (F s) i)) 0 := by
      unfold V2.centeredPhaseRateSq
      fun_prop
    exact dh.sqrt (band i).ne'
  constructor
  · intro i k
    change DifferentiableAt ℝ (fun s => V2.clockAmplitude 1 (1/19) K n *
      ((radial (F s) i:ℂ)*haloDirection k)) 0
    fun_prop
  · intro i k
    change DifferentiableAt ℝ (fun s => V2.clockAmplitude (matter (F s) i) (1/19)
      (radial (F s) i ^ 2 + matter (F s) i) n * haloDirection k) 0
    have root := (hp i).sqrt (pos i).ne'
    have unit : DifferentiableAt ℝ
        (fun s => V2.harmonicPhaseStep (1/19) (radial (F s) i ^2 + matter (F s) i)) 0 := by
      simp only [V2.harmonicPhaseStep,Complex.mk_eq_add_mul_I]
      fun_prop
    unfold V2.clockAmplitude
    fun_prop

theorem runSmooth (p : Setup) (n : ℕ) : regular (fun s => run p (F s) n) := by
  have init (m : ℕ) : regular (fun s => Dynamic.join p.cut (source p.a p.pitch p.A m)
      (CubeBath.change p.sign (bg (F s) m))) := by
    obtain ⟨u,v⟩ := initSmooth F hF hz m
    constructor
    · intro i k
      by_cases h : depth i ≤ p.cut
      · simp [Dynamic.join,h]
      · simpa [Dynamic.join,h,CubeBath.change] using u i k
    · intro i k
      by_cases h : depth i ≤ p.cut
      · simp [Dynamic.join,h]
      · cases z : p.sign i
        · simpa [Dynamic.join,h,CubeBath.change,z] using v i k
        · simpa [Dynamic.join,h,CubeBath.change,z] using (v i k).neg
  induction n using Nat.twoStepInduction with
  | zero => exact init 0
  | one => exact init 1
  | more n u v =>
    exact nextSmooth (x:=fun s => run p (F s) n) (y:=fun s => run p (F s) (n+1)) u v

theorem netSmooth (p : Setup) (N : ℕ) (t : ℤ) (w : Flyby.Bond) :
    DifferentiableAt ℝ (fun s => net p N t w (F s)) 0 := by
  have flow (n : ℕ) (i : CubicSite) (d : C19Neighbor) :
      DifferentiableAt ℝ (fun s => Carrier.flow (run p (F s)) n i d) 0 := by
    have u (m : ℕ) (j : CubicSite) : DifferentiableAt ℝ (fun s => Carrier.amp (run p (F s)) m j) 0 :=
      (runSmooth F hF hz p m).1 j 0
    unfold Carrier.flow Carrier.flux dotR
    simp only [Complex.normSq_apply,Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im]
    fun_prop
  unfold net CubeBath.readFlux Flyby.plane
  apply DifferentiableAt.fun_sum
  intro i _
  apply DifferentiableAt.fun_sum
  intro d _
  by_cases h : t ≤ depth i ∧ depth (nb i d) < t
  · simp only [h]
    apply DifferentiableAt.const_mul
    apply DifferentiableAt.fun_sum
    exact fun n _ => flow n i d
  · simp only [h]
    exact differentiableAt_const _
end

def region (p : Setup) (N : ℕ) := reach p.A (2*N+3)

theorem close (A : Patch) (n : ℕ) {i : CubicSite} (hi : i ∈ reach A n) (d : C19Neighbor) :
    nb i d ∈ reach A (n+1) :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨i,hi,Finset.mem_image.mpr ⟨d,Finset.mem_univ _,rfl⟩⟩)

/-- The entire nonlinear evolution inside the detector cone depends only on
two input layers on a finite region. No boundary condition is imposed. -/
theorem coneEq (p : Setup) (N : ℕ) {x y : Profile}
    (agree : ∀ i ∈ region p N, x i = y i) (n m : ℕ) (i : CubicSite)
    (hi : i ∈ reach p.A m) (small : m+n ≤ 2*N+3) :
    same (run p x n) (run p y n) i ∧ same (run p x (n+1)) (run p y (n+1)) i := by
  induction n generalizing i m with
  | zero =>
    have w := agree i (reachMono p.A (show m ≤ 2*N+3 by omega) hi)
    have h (k : ℕ) : same (Dynamic.join p.cut (source p.a p.pitch p.A k)
        (CubeBath.change p.sign (bg x k))) (Dynamic.join p.cut (source p.a p.pitch p.A k)
        (CubeBath.change p.sign (bg y k))) i := by
      simp [same,Dynamic.join,CubeBath.change,bg,rotatingLayers,radial,matter,w]
    exact ⟨h 0,h 1⟩
  | succ n ih =>
    obtain ⟨u,v⟩ := ih m i hi (by omega)
    refine ⟨v,?_⟩
    rw [forced (freeRun p x) n,forced (freeRun p y) n]
    exact locality _ u v (fun d => (ih (m+1) _ (close _ _ hi d) (by omega)).2)

theorem exactNet (p : Setup) (N : ℕ) (t : ℤ) (w : Flyby.Bond) {x y : Profile}
    (agree : ∀ i ∈ region p N, x i = y i) : net p N t w x = net p N t w y := by
  unfold net CubeBath.readFlux Flyby.plane
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro d _
  split
  · apply congrArg (fun a : ℝ => w i d * a)
    apply Finset.sum_congr rfl
    intro n hn
    have l := Finset.mem_range.mp hn
    have c (k : ℕ) (hk : k ≤ n+2) (j : CubicSite) (hj : j ∈ reach p.A (N+2)) :
        Carrier.amp (run p x) k j = Carrier.amp (run p y) k j :=
      congrFun (coneEq p N agree k (N+2) j hj (by omega)).1.2 0
    have a := reachMono p.A (show N+1 ≤ N+2 by omega) hi
    have b := close p.A (N+1) hi d
    rw [Carrier.flow,Carrier.flow,c n (by omega) i a,c (n+1) (by omega) i a,c _ le_rfl i a,
        c n (by omega) _ b,c (n+1) (by omega) _ b,c _ le_rfl _ b]
  · rfl

abbrev Input (p : Setup) (N : ℕ) := ↥(region p N) → ℝ × ℝ
def restrictP (p : Setup) (N : ℕ) (x : Profile) : Input p N := fun i => x i.val
def liftP (p : Setup) (N : ℕ) (u : Input p N) : Profile :=
  fun i => if h : i ∈ region p N then u ⟨i,h⟩ else 0
def measure (p : Setup) (N : ℕ) (t : ℤ) (u : Input p N) := net p N t (Flyby.offset 0) (liftP p N u)
def response (p : Setup) (N : ℕ) (t : ℤ) := fderiv ℝ (measure p N t) 0
theorem exactRate (p : Setup) (N : ℕ) (t : ℤ) (x : Profile) :
    HasDerivAt (fun s : ℝ => net p N t (Flyby.offset 0) (s • x)) (response p N t (restrictP p N x)) 0 := by
  have h : DifferentiableAt ℝ (measure p N t) 0 := by
    apply netSmooth (liftP p N)
    · intro i
      by_cases l : i ∈ region p N <;> simp [liftP,l]
      fun_prop
    · funext i
      simp [liftP]
  have d := (hasDerivAt_id' (0:ℝ)).smul_const (restrictP p N x)
  rw [one_smul] at d
  have a : HasFDerivAt (measure p N t) (response p N t) ((0:ℝ) • restrictP p N x) := by
    rw [zero_smul]
    exact h.hasFDerivAt
  apply (a.comp_hasDerivAt 0 d).congr_of_eventuallyEq
  filter_upwards with s
  apply exactNet
  intro i hi
  simp [liftP,restrictP,hi]

theorem symmetric (p : Setup) (x : Profile) (hx : ∀ i, x (mirror 0 i) = x i) (n : ℕ) :
    viewed 0 (run p x n) = run p x n := by
  have eq (k : ℕ) : viewed 0 (CubeBath.change p.sign (bg x k)) = CubeBath.change p.sign (bg x k) := by
    apply congrArg₂ (fun u v => (⟨u,v⟩ : Q))
    · funext i
      simp [CubeBath.change,p.pattern,bg,rotatingLayers,radial,matter,hx]
    · funext i
      simp [CubeBath.change,bg,rotatingLayers,radial,hx]
  have init (k : ℕ) :
      viewed 0 (Dynamic.join p.cut (prepared p.a p.pitch p.A k)
        (CubeBath.change p.sign (bg x k))) =
      Dynamic.join p.cut (prepared p.a p.pitch p.A k) (CubeBath.change p.sign (bg x k)) := by
    have hp (i : CubicSite) := congrFun (congrArg (fun x : Q => x.psi) (eq k)) i
    have hc (i : CubicSite) := congrFun (congrArg (fun x : Q => x.chi) (eq k)) i
    simp only [viewed,Function.comp_apply] at hp hc
    have mem (i : CubicSite) : mirror 0 i ∈ p.A ↔ i ∈ p.A := by
      simpa only [p.mask] using flipMember 0 p.A i
    simp only [Dynamic.join,viewed,Function.comp_def,sameDepth,prepared,mem,samePhase,hp,hc,vacuum]
  induction n using Nat.twoStepInduction with
  | zero => exact init 0
  | one => exact init 1
  | more k a b => rw [forced (freeRun p x) k,← mirrorAdvance,a,b]

theorem centered (p : Setup) (N : ℕ) (t : ℤ) (x : Profile) (hx : ∀ i, x (mirror 0 i) = x i) :
    net p N t (offset 0) x = 0 := by
  let q := run p x
  let b : ℤ := 0
  let F : Flyby.Bond := fun i d => ∑ n ∈ Finset.range N, Carrier.flow q n i d
  have eq (n) (i) : Carrier.amp q n i = Carrier.amp q n (mirror b i) :=
    congrArg (fun y : Q => y.chi i 0) (symmetric p x hx n).symm
  have refl (i d) : F i d = F (mirror b i) (flipDir d) := by
    apply Finset.sum_congr rfl
    intro n _
    rw [Carrier.flow,Carrier.flow,keepWeight,← mirroredNeighbor,← eq n i,← eq (n+1) i,← eq (n+2) i,
      ← eq n (nb i d),← eq (n+1) (nb i d),← eq (n+2) (nb i d)]
  have symD := CubeBath.reachSym _ _ p.mask (N+1)
  change Flyby.plane (reach p.A (N+1)) t (offset b) F = 0
  apply eq_zero_of_neg_eq
  conv_lhs => arg 1; arg 1; rw [← symD]
  rw [Flyby.plane,Flyby.plane,reflected,Finset.sum_image (Function.Involutive.injective (twice b)).injOn,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_neg_distrib]
  symm
  apply Fintype.sum_equiv flipDir
  intro d
  rw [← mirroredNeighbor,sameDepth,sameDepth,Flyby.offset,Flyby.offset,← mirroredNeighbor,armFlip,armFlip,← refl i d]
  split <;> ring


theorem evenZero (p : Setup) (N : ℕ) (t : ℤ) (x : Profile) (hx : ∀ i, x (mirror 0 i) = x i) :
    response p N t (restrictP p N x) = 0 := by
  have a := exactRate p N t x
  have e : (fun s : ℝ => net p N t (offset 0) (s • x)) = fun _ => (0:ℝ) :=
    funext fun s => centered p N t _ (fun i => by simp [hx])
  rw [e] at a
  exact a.unique (hasDerivAt_const _ _)

def clockRate (j : CubicSite) := c19SliceKernel j / χref
theorem live (j : CubicSite) : 0 < clockRate j :=
  div_pos (EmptyFar.kernelPositive _) (by norm_num)
theorem near (i : CubicSite) :
    Tendsto (fun j => (clockRate j)⁻¹ • point j i) cofinite (𝓝 ((χref : ℝ), (0:ℝ))) := by
  apply Tendsto.prodMk_nhds
  · have h := (fixedShift i).div c19_slice_kernel_asymptotic (by positivity)
    rw [div_self (by positivity : (1:ℝ)/(4*Real.pi) ≠ 0)] at h
    have t := h.const_mul (χref:ℝ)
    rw [mul_one] at t
    apply t.congr'
    filter_upwards [c19_slice_kernel_asymptotic.eventually_const_lt (by positivity : (0:ℝ) < 1/(4*Real.pi))] with j hj
    have k := EmptyFar.kernelPositive j
    have r : 0 < latticeRadius j := pos_of_mul_pos_left hj k.le
    change _ = (clockRate j)⁻¹ * c19SliceKernel (j+i)
    unfold clockRate
    simp only [Pi.div_apply]
    field_simp
  · apply (tendsto_const_nhds (x := (0:ℝ))).congr'
    have inj : Function.Injective (fun j:CubicSite=>j+i) := fun _ _ e=>add_right_cancel e
    filter_upwards [inj.tendsto_cofinite.eventually (eventually_cofinite_ne (0:CubicSite))] with j hj
    change 0 = (clockRate j)⁻¹ * FlatClock.L c19SliceKernel (j+i)
    rw [show FlatClock.L c19SliceKernel (j+i) = _ from c19_slice_kernel_fundamental (j+i),ite_eq_right hj,mul_zero]

open PulseFlyby (Flight)
variable (p : Setup) (N : ℕ)
def pos (t : ℤ) := 0 < net p N t mass 0
def x (j : CubicSite) (t : ℤ) (s : ℝ) :=
  net p N t (offset 0) (s • point j) / net p N t mass (s • point j)
def sensor (t : ℤ) : Input p N →L[ℝ] ℝ :=
  (net p N t mass 0)⁻¹ • response p N t
def dx (j : CubicSite) (t : ℤ) := sensor p N t (restrictP p N (point j))

theorem origin (j : CubicSite) (t : ℤ) : x p N j t 0 = 0 := by
  simp [x,centered p N t 0 (fun _ => rfl)]

theorem slope (j : CubicSite) (t : ℤ) (h : pos p N t) :
    HasDerivAt (x p N j t) (dx p N j t) 0 := by
  have nz : net p N t mass 0 ≠ 0 := ne_of_gt h
  have dh := netSmooth (fun s : ℝ => s • point j)
    (fun i => by simp only [Pi.smul_apply]; fun_prop) (zero_smul _ _) p N t mass
  have u := (exactRate p N t (point j)).div dh.hasDerivAt (by simpa using nz)
  simp only [zero_smul,centered p N t 0 (fun _ => rfl),zero_mul,sub_zero] at u
  have e : dx p N j t = response p N t (restrictP p N (point j)) * net p N t mass 0 / net p N t mass 0 ^ 2 := by
    simp [dx,sensor]
    field_simp
  rw [e]
  exact u

variable (j : CubicSite)
def heading (a b : ℤ) (s : ℝ) :=
  Real.arctan ((x p N j b s - x p N j a s) / Flyby.separation a b)

theorem headingRate (a b : ℤ) (l : pos p N a) (h : pos p N b) :
    HasDerivAt (heading p N j a b) ((dx p N j b - dx p N j a) / Flyby.separation a b) 0 := by
  have u := (Real.hasDerivAt_arctan _).comp 0
    (((slope p N j b h).sub (slope p N j a l)).div_const (Flyby.separation a b))
  unfold heading
  simpa [Function.comp_def,origin] using! u

variable (f : Flight)
def angle (s : ℝ) := heading p N j f.a f.c s - heading p N j f.d f.e s
def transfer : Input p N →L[ℝ] ℝ :=
  (separation f.a f.c)⁻¹ • (sensor p N f.c - sensor p N f.a) -
  (separation f.d f.e)⁻¹ • (sensor p N f.e - sensor p N f.d)
def coeff := transfer p N f (restrictP p N (point j)) / clockRate j

theorem readout (h : ∀ t, PulseFlyby.onPath f t → pos p N t) :
    Tendsto (fun s => angle p N j f s / relativeDent s 0 j) (𝓝[≠] 0)
      (𝓝 (coeff p N j f)) := by
  have z : angle p N j f 0 = 0 := by simp [angle,heading,origin]
  have k : HasDerivAt (angle p N j f) (PulseFlyby.project f (dx p N j)) 0 :=
    (headingRate p N j _ _ (h _ (.inl rfl)) (h _ (.inr (.inl rfl)))).sub
      (headingRate p N j _ _ (h _ (.inr (.inr (.inl rfl)))) (h _ (.inr (.inr (.inr rfl)))))
  have a := k.tendsto_slope_zero
  have d := ((measured_point_response 0).2.1 j).tendsto_slope_zero
  simp only [zero_add,z,Standard.zeroDent,sub_zero,smul_eq_mul] at a d
  have eq : transfer p N f (restrictP p N (point j)) = PulseFlyby.project f (dx p N j) := by
    simp [transfer,PulseFlyby.project,dx,div_eq_inv_mul]
  unfold coeff
  rw [eq]
  apply (a.div d (live j).ne').congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact mul_div_mul_left _ _ (inv_ne_zero (show s ≠ 0 from hs))

def reflectedPoint (j : CubicSite) : Profile := fun i => point j (mirror 0 i)
def contrast : Input p N :=
  (clockRate j)⁻¹ • restrictP p N (point j) -
  (clockRate j)⁻¹ • restrictP p N (reflectedPoint j)

theorem doubled : transfer p N f (contrast p N j) = 2 * coeff p N j f := by
  have eq (t : ℤ) :
      response p N t (restrictP p N (point j)) + response p N t (restrictP p N (reflectedPoint j)) = 0 := by
    rw [← map_add]
    apply evenZero p N t (point j + reflectedPoint j)
    intro i
    simp [reflectedPoint,twice,add_comm]
  have sym : transfer p N f (restrictP p N (point j)) +
      transfer p N f (restrictP p N (reflectedPoint j)) = 0 := by
    rw [← map_add]
    simp [transfer,sensor,eq]
  rw [contrast,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,eq_neg_of_add_eq_zero_left sym]
  unfold coeff
  rw [eq_neg_of_add_eq_zero_left sym,div_eq_inv_mul]
  ring

theorem contrastZero :
    Tendsto (contrast p N) cofinite (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  simpa only [sub_self] using! (near i.val).sub (near (mirror 0 i.val))

theorem fixedRecord :
    Tendsto (fun k => coeff p N k f) cofinite (𝓝 0) := by
  have h := (((transfer p N f).continuous.tendsto 0).comp (contrastZero p N)).div_const 2
  simpa [Function.comp_def,doubled] using h

theorem necessaryGain :
    2 * |coeff p N j f| ≤ ‖transfer p N f‖ * ‖contrast p N j‖ := by
  have h := (transfer p N f).le_opNorm (contrast p N j)
  simpa [doubled,Real.norm_eq_abs,abs_mul] using h

/-- Weak source first, complete recording second, increasing impact last.
The receiver geometry and the starting layers are allowed to move. -/
def four (P : ℕ → Setup) (J : ℕ → CubicSite) (F : ℕ → Flight) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ᶠ n in atTop,
    (∀ t, PulseFlyby.onPath (F i) t → pos (P i) n t) ∧
    ∀ᶠ s in 𝓝[≠] (0:ℝ), |angle (P i) n (J i) (F i) s / relativeDent s 0 (J i) - 4| < ε

theorem fullGain {P : ℕ → Setup} {J : ℕ → CubicSite} {F : ℕ → Flight}
    (win : four P J F) (b : ℝ) (hb : b < 8) :
    ∀ᶠ i in atTop, ∀ᶠ n in atTop,
      b < ‖transfer (P i) n (F i)‖ * ‖contrast (P i) n (J i)‖ := by
  filter_upwards [win ((8-b)/4) (by linarith)] with i hi
  filter_upwards [hi] with n hn
  obtain ⟨ok,cut⟩ := hn
  have h := le_of_tendsto ((readout (P i) n (J i) (F i) ok).sub_const 4).abs
    (cut.mono fun _ e => e.le)
  apply lt_of_lt_of_le _ (necessaryGain _ _ _ _)
  linarith [(abs_le.mp h).1,le_abs_self (coeff (P i) n (J i) (F i))]

/-- If the full answer is four at fixed geometry, the contribution beyond
EVERY finite prefix must itself approach four in the large-impact limit. -/
theorem tailRequired {J : ℕ → CubicSite} (far : Tendsto J atTop cofinite)
    (win : four (fun _ => p) J (fun _ => f)) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ᶠ n in atTop,
      |(coeff p n (J i) f - coeff p N (J i) f) - 4| < ε := by
  have small := ((fixedRecord p N f).comp far).abs
  rw [abs_zero] at small
  filter_upwards [win (ε/3) (by positivity),small.eventually (gt_mem_nhds (half_pos he))] with i hi tiny
  change |coeff p N (J i) f| < ε/2 at tiny
  filter_upwards [hi] with n hn
  obtain ⟨ok,cut⟩ := hn
  have h : |coeff p n (J i) f - 4| ≤ ε/3 :=
    le_of_tendsto ((readout p n (J i) f ok).sub_const 4).abs (cut.mono fun _ e => e.le)
  rw [abs_lt] at tiny ⊢
  rw [abs_le] at h
  constructor <;> linarith

#print axioms readout
#print axioms doubled
#print axioms fixedRecord
#print axioms fullGain
#print axioms tailRequired

theorem shiftAxis (q : Q) (i : CubicSite) (h : axial q (j+i)) :
    axial (PopulatedFlight.shift j q) i := by
  simpa only [axial,PopulatedFlight.shift] using h

/-- Admissibility is checked on the populated side before joining the pulse. -/
theorem valid : ∀ᶠ s : ℝ in 𝓝 0, Bath (fun n => CubeBath.change p.sign (bg (s • point j) n)) := by
  filter_upwards [environment] with s h
  have eq (n : ℕ) : bg (s • point j) n = PopulatedFlight.shift j (Stage2.history s n) := by
    apply congrArg₂ (fun u v => (⟨u,v⟩ : Q))
    · exact funext fun i => (actual j s n i).1
    · exact funext fun i => (actual j s n i).2
  have ax (n : ℕ) (i : CubicSite) : axial (bg (s • point j) n) i := by
    rw [eq]
    exact shiftAxis _ _ _ (h.1.axis n (j+i))
  have freeB : Stage1.FreelyEvolves Wave.tick (bg (s • point j)) := by
    rw [funext eq]
    exact PopulatedFlight.freeShift j s h.1.free
  constructor
  · intro n
    simp only [forced freeB n,CubeBath.step p.sign _ _ (ax (n+1))]
    exact native _ _ _
  · exact fun n i => CubeBath.axis p.sign (ax n i)
  · intro n i
    rw [eq]
    simpa only [CubeBath.change,PopulatedFlight.shift] using h.1.radius n (j+i)
  · intro n i
    rw [eq]
    cases z : p.sign i <;> simpa [CubeBath.change,z,PopulatedFlight.shift] using h.1.bound n (j+i)
  · intro n i
    rw [eq]
    cases z : p.sign i <;> simpa [CubeBath.change,z,PopulatedFlight.shift] using h.1.present n (j+i)

def loss (m : ℕ) (s : ℝ) :=
  1 - Receiver.watch (run p (s • point j)) 0 m / Receiver.watch (run p 0) 0 m

theorem calibrated {m : ℕ} (hm : 0 < m) (quiet : p.cut + 2*(m:ℤ) ≤ depth 0) :
    ∀ᶠ s : ℝ in 𝓝 0, loss p j m s = relativeDent s 0 j := by
  have eq (s : ℝ) (ok : Bath (fun n => CubeBath.change p.sign (bg (s • point j) n)))
      (h : ∀ n, V37CycleClockLoad.clock (Stage2.history s n) j = rad s j / 19) :
      Receiver.watch (run p (s • point j)) 0 m = Wave.tick * m * (rad s j/19) := by
    have tick (k : ℕ) (hk : k ∈ Finset.range m) :
        EntranceTiming.tickRate (run p (s • point j)) (k+1) 0 = rad s j / 19 := by
      have l := Finset.mem_range.mp hk
      have a := ((cone (a := source p.a p.pitch p.A) (cut := p.cut) (free _ _ _) ok.free k 0).2
        (by omega)).2
      have b : (run p (s • point j) (k+1)).chi 0 = (Stage2.history s (k+1)).chi j := by
        apply a.trans
        simpa [viewedShift,CubeBath.change] using (actual j s (k+1) 0).2
      rw [← h (k+1)]
      simp only [EntranceTiming.tickRate,V37CycleClockLoad.clock,V37CycleClockLoad.y,b]
    unfold Receiver.watch
    rw [Finset.sum_congr rfl tick]
    simp [mul_assoc]
  have e : ∀ᶠ s : ℝ in 𝓝 0, Receiver.watch (run p (s • point j)) 0 m =
      Wave.tick * m * (rad s j/19) := by
    filter_upwards [valid p j,point_histories] with s a b
    exact eq s a (fun n => (b.2 n).2.1 j)
  filter_upwards [e,point_histories] with s a b
  have d := e.self_of_nhds
  rw [zero_smul] at d
  have t : Wave.tick * (m:ℝ) ≠ 0 := by
    change 1/19*(m:ℝ) ≠ 0
    positivity
  have u : V37CycleClockLoad.clock (bodyHistory c19SliceKernel s 0) j = rad s j / 19 :=
    (b.2 0).2.1 j
  rw [loss,a,d,mul_div_mul_left _ _ t]
  unfold relativeDent bodyDent
  rw [u]
  simp [rad,radius]

theorem measured {m : ℕ} (hm : 0 < m) (quiet : p.cut + 2*(m:ℤ) ≤ depth 0)
    (h : ∀ t, PulseFlyby.onPath f t → pos p N t) :
    Tendsto (fun s => angle p N j f s / loss p j m s) (𝓝[≠] 0)
      (𝓝 (coeff p N j f)) := by
  apply (readout p N j f h).congr'
  filter_upwards [(calibrated p j hm quiet).filter_mono nhdsWithin_le_nhds] with s hs
  rw [hs]

/-- Even one sufficiently accurate common cutoff would contradict four.
The cutoff can include arbitrarily many returns. -/
theorem noCommonCut {J : ℕ → CubicSite} (far : Tendsto J atTop cofinite)
    (stable : ∀ᶠ i in atTop, ∀ᶠ n in atTop,
      |coeff p n (J i) f - coeff p N (J i) f| ≤ 3) :
    ¬ four (fun _ => p) J (fun _ => f) := by
  intro win
  obtain ⟨i,a,b⟩ := (stable.and (tailRequired p N f far win 1 (by norm_num))).exists
  obtain ⟨n,u,v⟩ := (a.and b).exists
  linarith [(abs_le.mp u).2,(abs_lt.mp v).1]

#print axioms valid
#print axioms measured
#print axioms noCommonCut

end LightDeflection.ImpactResponse
