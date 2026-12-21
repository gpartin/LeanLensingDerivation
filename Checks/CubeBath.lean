import LightDeflection.EncounterMirror
import Checks.InverseLight
noncomputable section
namespace LightDeflection.CubeBath
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 800000

abbrev Pattern := CubicSite → Bool

/-- Count odd coordinates. The majority rule has no direction or continuous parameter. -/
def majority (i : CubicSite) : Bool := decide (2 ≤ i 0 % 2 + i 1 % 2 + i 2 % 2)

def change (b : Pattern) (x : Q) : Q :=
  ⟨fun i => if b i then -x.psi i else x.psi i,x.chi⟩

theorem axis (b : Pattern) {x : Q} {i : CubicSite} (h : axial x i) :
    axial (change b x) i := by
  rcases h with ⟨a,c,d,e⟩
  cases z : b i <;> simp [axial,change,z,a,c,d,e]

theorem sameDensity (p : C3) : density (-p) = density p := by
  simp [density]

theorem flat {x : Q} (h : ∀ i, axial x i) (i : CubicSite) :
    lap (W x) i = 0 := by
  have z : W x = 0 := funext (fun j => axialArea (h j))
  funext k
  simp [z,lap,scalarC19Laplacian]

theorem step (b : Pattern) (x y : Q) (h : ∀ i, axial y i) :
    change b (advance Wave.tick x y) = advance Wave.tick (change b x) (change b y) := by
  have p := flat h
  have r := flat (x := change b y) (fun i => axis b (h i))
  have az (a : C3) : adj a 0 = 0 := by
    funext k
    fin_cases k <;> simp [adj]
  unfold change at r
  apply congrArg₂ (fun u v => (⟨u,v⟩ : Q))
  · funext i k
    simp only [advance,change,advanceRow,kickP,c3Add,c3ScaleReal,p,r,az]
    cases b i <;> simp [sameDensity,advanceRow,c3Add,c3ScaleReal]
    ring
  · funext i k
    simp only [advance,change,advanceRow,kickC,c3Add,c3ScaleReal,p,r,az]
    cases b i <;> simp [sameDensity]

def bath (b : Pattern) (s : ℝ) (n : ℕ) := change b (Stage2.history s n)

theorem admissible (b : Pattern) {s : ℝ} (h : Bath (Stage2.history s)) :
    Bath (bath b s) := by
  constructor
  · intro n
    have eq : bath b s (n+2) = advance Wave.tick (bath b s n) (bath b s (n+1)) := by
      unfold bath
      rw [forced h.free n,step b _ _ (h.axis _)]
    rw [eq]
    exact native _ _ _
  · exact fun n i => axis b (h.axis n i)
  · exact h.radius
  · intro n i
    cases z : b i <;> simpa [bath,change,z] using h.bound n i
  · intro n i
    cases z : b i <;> simpa [bath,change,z] using h.present n i

def flight (b : Pattern) (j : CubicSite) (s : ℝ) :=
  cross (depth j) (source exampleLaunch (Real.pi/3) (tandem j)) (bath b s)

theorem valid (b : Pattern) (j : CubicSite) :
    ∀ᶠ s : ℝ in 𝓝 0, Bath (bath b s) ∧ Stage1.FreelyEvolves Wave.tick (flight b j s) := by
  filter_upwards [environment] with s h
  exact ⟨admissible b h.1,free _ _ _⟩

theorem flips (i : CubicSite) (h : depth i % 2 = 0) :
    majority (lead i) ≠ majority i := by
  have z : lead i 0 = i 0 + 0 := rfl
  have u : lead i 1 = i 1 + 1 := rfl
  have v : lead i 2 = i 2 + 1 := rfl
  unfold depth at h
  simp only [majority,z,u,v]
  by_cases a : 2 ≤ i 0 % 2 + i 1 % 2 + i 2 % 2
  · have r : ¬ 2 ≤ (i 0+0) % 2 + (i 1+1) % 2 + (i 2+1) % 2 := by omega
    rw [decide_eq_false r,decide_eq_true a]
    decide
  · have r : 2 ≤ (i 0+0) % 2 + (i 1+1) % 2 + (i 2+1) % 2 := by omega
    rw [decide_eq_true r,decide_eq_false a]
    decide

def direct (j : CubicSite) (s : ℝ) := gain * (PulseEntry.path j s 2).chi (nose j 1) 0

theorem front (b : Pattern) (j : CubicSite) {s : ℝ} (h : Bath (Stage2.history s)) :
    let i := nose j 1
    let l := nose j 2
    let x := (flight b j s 3).chi l 0
    let p := (bath b s 2).psi i 2
    let q := (bath b s 2).psi l 2
    x = direct j s * (1 + star q * p / 361) := by
  intro i l x p q
  have h' := admissible b h
  have a : Arrival (flight b j s) (bath b s) 0 i :=
    incoming (cut := depth j) (a := source exampleLaunch (Real.pi/3) (tandem j))
      (free _ _ _) h'.free h'.axis 0 i (by unfold i; rw [atDepth]; norm_num)
  have v : Arrival (flight b j s) (bath b s) 1 l :=
    incoming (cut := depth j) (a := source exampleLaunch (Real.pi/3) (tandem j))
      (free _ _ _) h'.free h'.axis 1 l (by unfold l; rw [atDepth]; norm_num)
  have bj : back i = j := Matter.tipBack j 0
  have bi : back l = i := Matter.tipBack j 1
  have empty : W (flight b j s 1) j = 0 := by
    funext k
    fin_cases k <;> simp [W,wedge,flight,cross,evolve,Dynamic.join,source,prepared]
  have z : (flight b j s 2).psi i 0 = 0 := by simpa [bj,empty] using a.psi
  have m : (flight b j s 1).chi j 0 = (PulseEntry.path j s 1).chi j 0 := by
    simp [PulseEntry.path,lit,Modes.setup,pair,packet,flight,cross,evolve,Dynamic.join]
  have c : (flight b j s 2).chi i 0 = (PulseEntry.path j s 2).chi i 0 := by
    have w : (PulseEntry.path j s 2).chi i 0 = gain * (PulseEntry.path j s 1).chi j 0 :=
      (PulseEntry.entry j h).1
    rw [w]
    simpa [bj,empty,m] using a.chi
  have area : W (flight b j s 2) i 1 = (PulseEntry.path j s 2).chi i 0 * p := by
    change (flight b j s 2).chi i 0 * (flight b j s 2).psi i 2 -
      _ * (flight b j s 2).psi i 0 = _
    rw [z,c,a.matter,mul_zero,sub_zero]
  change (flight b j s (1+2)).chi l 0 = _
  rw [v.chi,bi,area,c]
  unfold direct q i
  ring

theorem reflectedPattern (r : ℕ) (i : CubicSite) :
    majority (mirror (2*(r:ℤ)) i) = majority i := by
  simp [majority,mirror]
  omega

/-- A discrete alternative with the *same* input, clock profile and matter
density. The coupling correction is reversed, including at nonzero source. -/
theorem reversal (r L : ℕ) {s : ℝ} (h : Bath (Stage2.history s)) :
    let j := RadarMatch.start r L
    let a := (flight majority j s 3).chi (nose j 2) 0
    let x := (PulseEntry.path j s 3).chi (nose j 2) 0
    a - direct j s = -(x - direct j s) ∧ a ≠ x := by
  intro j a x
  have he : depth (nose j 1) % 2 = 0 := by
    rw [atDepth,show depth j = _ from RadarMatch.startDepth r L]
    omega
  have c : majority (nose j 2) ≠ majority (nose j 1) := by
    rw [show nose j 2 = lead (nose j 1) from nextNose j 1]
    exact flips _ he
  let P := (Stage2.history s 2).psi (nose j 1) 2
  let Q := (Stage2.history s 2).psi (nose j 2) 2
  have q : x = direct j s * (1 + star Q * P / 361) := (PulseEntry.entry j h).2.2.2.2.1
  have u : a = direct j s * (1 - star Q * P / 361) := by
    unfold a
    rw [front majority j h]
    unfold P Q
    cases d : majority (nose j 2) <;> cases e : majority (nose j 1) <;>
      simp [d,e] at c
    all_goals simp [bath,change,d,e,sub_eq_add_neg,neg_div]
  have nz : direct j s * (star Q * P) ≠ 0 :=
    mul_ne_zero (mul_ne_zero gainNe (PulseEntry.entry j h).2.1)
      (mul_ne_zero (star_ne_zero.mpr (h.present 2 _)) (h.present 2 _))
  rw [u,q]
  constructor
  · ring
  · intro k
    apply nz
    linear_combination -(361/2 : ℂ) * k

/-- A spatially uniform relative phase, including Ψ ↦ −Ψ. -/
def rotateP (z : ℂ) (q : Q) : Q := ⟨fun i k => z * q.psi i k,q.chi⟩

theorem rotateLap (z : ℂ) (q : Q) (i : CubicSite) (k : Fin 3) :
    lap (W (rotateP z q)) i k = z * lap (W q) i k := by
  have w (j : CubicSite) : W (rotateP z q) j k = z * W q j k := by
    fin_cases k <;> simp [W,rotateP,wedge] <;> ring
  simp only [lap,scalarC19Laplacian,w,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  ring

theorem rotateStep (z : ℂ) (hz : LeanMetric.unit z) (x y : Q) :
    rotateP z (advance Wave.tick x y) =
      advance Wave.tick (rotateP z x) (rotateP z y) := by
  have n : Complex.normSq z = 1 := by
    simpa [Complex.normSq_apply,pow_two] using MaxwellReuse.unitParts hz
  have den (i : CubicSite) : density ((rotateP z y).psi i) = density (y.psi i) := by
    simp [density,rotateP,Complex.normSq_mul,n]
  have p (i : CubicSite) (k : Fin 3) :
      adj (y.chi i) (lap (W (rotateP z y)) i) k = z * adj (y.chi i) (lap (W y) i) k := by
    fin_cases k <;> simp [adj,rotateLap] <;> ring
  have c (i : CubicSite) (k : Fin 3) :
      adj ((rotateP z y).psi i) (lap (W (rotateP z y)) i) k =
        adj (y.psi i) (lap (W y) i) k := by
    have term (u v : Fin 3) :
        star ((rotateP z y).psi i u) * lap (W (rotateP z y)) i v =
          star (y.psi i u) * lap (W y) i v := by
      rw [rotateLap]
      change star (z * _) * _ = _
      rw [star_mul, mul_assoc,← mul_assoc (star z),show star z * z = 1 from hz,one_mul]
    have t (u v : Fin 3) :
        starRingEnd ℂ ((rotateP z y).psi i u) * lap (W (rotateP z y)) i v =
          starRingEnd ℂ (y.psi i u) * lap (W y) i v := term u v
    fin_cases k <;> simp [adj,neg_mul,t]
  have ch : (rotateP z y).chi = y.chi := rfl
  have ps (q : Q) (i : CubicSite) (k : Fin 3) : (rotateP z q).psi i k = z*q.psi i k := rfl
  apply congrArg₂ (fun u v => (⟨u,v⟩ : Q))
  · funext i k
    simp only [advance,advanceRow,kickP,c3Add,c3ScaleReal,den,ch,p,ps]
    ring
  · funext i k
    simp only [advance,advanceRow,kickC,c3Add,c3ScaleReal,den,ch,c]
    rfl

def rotated (z : ℂ) (q : History) : History := fun n => rotateP z (q n)

theorem rotateFree (z : ℂ) (hz : LeanMetric.unit z) (q : History)
    (h : Stage1.FreelyEvolves Wave.tick q) :
    Stage1.FreelyEvolves Wave.tick (rotated z q) := by
  intro n
  unfold rotated
  rw [forced h n,rotateStep z hz]
  exact native _ _ _

theorem sameFlux (z : ℂ) (q : History) (n : ℕ) (i : CubicSite) (d : C19Neighbor) :
    Carrier.flow (rotated z q) n i d = Carrier.flow q n i d := rfl

/-- Whole records, including all returns, at an arbitrary receiver. -/
def readFlux (q : History) (A : Patch) (N : ℕ) (t : ℤ) (w : Flyby.Bond) :=
  Flyby.plane (reach A (N+1)) t w (fun i d =>
    ∑ n ∈ Finset.range N, Carrier.flow q n i d)

theorem unchanged (z : ℂ) (hz : LeanMetric.unit z) (q : History)
    (h : Stage1.FreelyEvolves Wave.tick q) :
    Stage1.FreelyEvolves Wave.tick (rotated z q) ∧
    (∀ A N t w, readFlux (rotated z q) A N t w = readFlux q A N t w) ∧
    ∀ i, RadarMatch.stamp (rotated z q) i = RadarMatch.stamp q i := by
  refine ⟨rotateFree z hz q h,fun _ _ _ _ => rfl,fun i => ?_⟩
  rfl

theorem controlMirror (r L n : ℕ) :
    let j := RadarMatch.start r L
    viewed (2*(r:ℤ)) (flight majority j 0 n) = flight majority j 0 n := by
  intro j
  let m := 2*(r:ℤ)
  have sym : reflected m (tandem j) = tandem j := by
    rw [show m = lateral j by unfold j m; rw [RadarMatch.startSide]]
    exact tandemSymmetry j
  have eq (k : ℕ) : viewed m (bath majority 0 k) = bath majority 0 k := by
    have h := gravityMirror (b := m) (s := 0) (.inr rfl) k
    have a (i : CubicSite) := congrFun (congrArg (fun x : Q => x.psi) h) i
    have c (i : CubicSite) := congrFun (congrArg (fun x : Q => x.chi) h) i
    simp only [viewed,Function.comp_apply] at a c
    apply congrArg₂ (fun u v => (⟨u,v⟩ : Q))
    · funext i
      simp only [Function.comp_apply,bath,change,a,show majority (mirror m i) = _ from reflectedPattern r i]
    · exact funext c
  have init (k : ℕ) :
      viewed m (Dynamic.join (depth j) (prepared exampleLaunch (Real.pi/3) (tandem j) k)
        (bath majority 0 k)) =
      Dynamic.join (depth j) (prepared exampleLaunch (Real.pi/3) (tandem j) k) (bath majority 0 k) := by
    have hp (i : CubicSite) := congrFun (congrArg (fun x : Q => x.psi) (eq k)) i
    have hc (i : CubicSite) := congrFun (congrArg (fun x : Q => x.chi) (eq k)) i
    simp only [viewed,Function.comp_apply] at hp hc
    have mem (i : CubicSite) : mirror m i ∈ tandem j ↔ i ∈ tandem j := by
      simpa only [sym] using flipMember m (tandem j) i
    simp only [Dynamic.join,viewed,Function.comp_def,sameDepth,prepared,mem,samePhase,hp,hc,vacuum]
  have h : Stage1.FreelyEvolves Wave.tick (flight majority j 0) := free _ _ _
  induction n using Nat.twoStepInduction with
  | zero => exact init 0
  | one => exact init 1
  | more k a b => rw [forced h k,← mirrorAdvance,a,b]

theorem reachSym (A : Patch) (b : ℤ) (sym : reflected b A = A) (n : ℕ) :
    reflected b (reach A n) = reach A n := by
  ext i
  have h := EmptyFar.mirrorBand A sym n (depth i)
  have v := flipMember b ((reach A n).filter (fun j => depth j = depth i)) (mirror b i)
  rw [h,twice] at v
  have u := flipMember b (reach A n) (mirror b i)
  rw [twice] at u
  exact u.trans (by simpa only [Finset.mem_filter,sameDepth,and_true] using v.symm)

/-- Full source-off flux moment, every recording length and every plane.
This uses the same aperture as Carrier.centered. -/
theorem centered (r L N : ℕ) (t : ℤ) :
    let j := RadarMatch.start r L
    readFlux (flight majority j 0) (tandem j) N t (offset (2*(r:ℤ))) = 0 := by
  intro j
  let q := flight majority j 0
  let b := 2*(r:ℤ)
  let F : Flyby.Bond := fun i d => ∑ n ∈ Finset.range N, Carrier.flow q n i d
  have eq (n) (i) : Carrier.amp q n i = Carrier.amp q n (mirror b i) :=
    congrArg (fun y : Q => y.chi i 0) (controlMirror r L n).symm
  have refl (i d) : F i d = F (mirror b i) (flipDir d) := by
    apply Finset.sum_congr rfl
    intro n _
    rw [Carrier.flow,Carrier.flow,keepWeight,← mirroredNeighbor,← eq n i,← eq (n+1) i,← eq (n+2) i,
      ← eq n (nb i d),← eq (n+1) (nb i d),← eq (n+2) (nb i d)]
  have sym : reflected b (tandem j) = tandem j := by
    rw [show b = lateral j by unfold j b; rw [RadarMatch.startSide]]
    exact tandemSymmetry j
  have symD := reachSym _ _ sym (N+1)
  change Flyby.plane (reach (tandem j) (N+1)) t (offset b) F = 0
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

#print axioms valid
#print axioms reversal
#print axioms unchanged
#print axioms centered

/-- The sign change survives subtraction of the source-off signal.
It is an exact identity in source strength on a neighborhood of zero. -/
theorem sourceChange (r L : ℕ) :
    let j := RadarMatch.start r L
    let l := nose j 2
    ∀ᶠ s : ℝ in 𝓝 0,
      (flight majority j s 3).chi l 0 - (flight majority j 0 3).chi l 0 =
      -((PulseEntry.path j s 3).chi l 0 - (PulseEntry.path j 0 3).chi l 0) := by
  intro j l
  filter_upwards [environment] with s hs
  have h := (reversal r L hs.1).1
  have h₀ := (reversal r L environment.self_of_nhds.1).1
  have c : direct j s = direct j 0 := by
    unfold direct
    rw [(PulseEntry.entry j hs.1).1,(PulseEntry.entry j environment.self_of_nhds.1).1]
    exact congrArg (fun x => gain * (gain * x))
      (congrFun (OpticalReflection.fixedStart (Modes.setup j) s 1 (.inr rfl)) j)
  change (flight majority j s 3).chi l 0 - direct j s =
    -((PulseEntry.path j s 3).chi l 0 - direct j s) at h
  change (flight majority j 0 3).chi l 0 - direct j 0 =
    -((PulseEntry.path j 0 3).chi l 0 - direct j 0) at h₀
  rw [c] at h
  linear_combination h - h₀

theorem sourceDerivative (r L : ℕ) :
    let j := RadarMatch.start r L
    let l := nose j 2
    HasDerivAt (fun s => (flight majority j s 3).chi l 0)
      (-(PulseInteractions.rates j 3).chi l 0) 0 := by
  intro j l
  have x := ((PulseInteractions.native j 3).1 l 0).neg
  apply (x.const_add ((flight majority j 0 3).chi l 0 + (PulseEntry.path j 0 3).chi l 0)).congr_of_eventuallyEq
  filter_upwards [sourceChange r L] with s hs
  change (flight majority j s 3).chi l 0 = _ + -(PulseEntry.path j s 3).chi l 0
  linear_combination hs

#print axioms sourceDerivative

open LeanEinstein.Stage2
open RadarMatch (Aligned start clock)
variable (p : Aligned) (N : ℕ)

theorem smooth (b : Pattern) (j : CubicSite) (n : ℕ) :
    regular (fun s => flight b j s n) := by
  have init (m : ℕ) : regular (fun s => Dynamic.join (depth j)
      (source exampleLaunch (Real.pi/3) (tandem j) m) (bath b s m)) := by
    obtain ⟨u,v⟩ := orbitSmooth m
    constructor
    · intro i k
      by_cases h : depth i ≤ depth j
      · simp [Dynamic.join,h]
      · simpa [Dynamic.join,h,bath,change] using u i k
    · intro i k
      by_cases h : depth i ≤ depth j
      · simp [Dynamic.join,h]
      · cases z : b i
        · simpa [Dynamic.join,h,bath,change,z] using v i k
        · simpa [Dynamic.join,h,bath,change,z] using (v i k).neg
  induction n using Nat.twoStepInduction with
  | zero => exact init 0
  | one => exact init 1
  | more n u v =>
    exact nextSmooth (x := fun s => flight b j s n) (y := fun s => flight b j s (n+1)) u v

def pulse := flight majority (start p.r p.L)
def net (t : ℤ) (w : Flyby.Bond) (s : ℝ) :=
  readFlux (pulse p s) (tandem (start p.r p.L)) N t w

theorem regularNet (t : ℤ) (w : Flyby.Bond) : DifferentiableAt ℝ (net p N t w) 0 := by
  have flow (n : ℕ) (i : CubicSite) (d : C19Neighbor) :
      DifferentiableAt ℝ (fun s => Carrier.flow (pulse p s) n i d) 0 := by
    have u (m : ℕ) (j : CubicSite) : DifferentiableAt ℝ (fun s => Carrier.amp (pulse p s) m j) 0 :=
      (smooth majority (start p.r p.L) m).1 j 0
    unfold Carrier.flow Carrier.flux dotR
    simp only [Complex.normSq_apply,Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im]
    fun_prop
  unfold net readFlux Flyby.plane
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

def arm := Flyby.offset (2*(p.r:ℤ))
def pos (t : ℤ) := 0 < net p N t mass 0
def x (t : ℤ) (s : ℝ) := net p N t (arm p) s / net p N t mass s
def dx (t : ℤ) := deriv (net p N t (arm p)) 0 / net p N t mass 0

theorem origin (t : ℤ) : net p N t (arm p) 0 = 0 := centered p.r p.L N t

theorem slope (t : ℤ) (h : pos p N t) : HasDerivAt (x p N t) (dx p N t) 0 := by
  have u := (regularNet p N t (arm p)).hasDerivAt.div (regularNet p N t mass).hasDerivAt
    (ne_of_gt h)
  have nz : net p N t mass 0 ≠ 0 := ne_of_gt h
  rw [origin,zero_mul,sub_zero,show deriv (net p N t (arm p)) 0 * net p N t mass 0 /
    net p N t mass 0 ^ 2 = dx p N t by unfold dx; field_simp] at u
  exact u

def heading (a b : ℤ) (s : ℝ) :=
  Real.arctan ((x p N b s - x p N a s) / Flyby.separation a b)

theorem headingRate (a b : ℤ) (l : pos p N a) (h : pos p N b) :
    HasDerivAt (heading p N a b) ((dx p N b - dx p N a) / Flyby.separation a b) 0 := by
  have u := (Real.hasDerivAt_arctan _).comp 0
    (((slope p N b h).sub (slope p N a l)).div_const (Flyby.separation a b))
  unfold heading
  simpa [Function.comp_def,x,origin] using! u

def clockLoss (s : ℝ) := 1 - Receiver.watch (pulse p s) (clock p.r) p.L /
  Receiver.watch (pulse p 0) (clock p.r) p.L

theorem clockLaw : ∀ᶠ s : ℝ in 𝓝 0, clockLoss p s = relativeDent s 0 (clock p.r) := by
  let j := start p.r p.L
  have quiet : depth j + 2*(p.L:ℤ) ≤ depth (clock p.r) := by
    unfold j
    rw [RadarMatch.startDepth,RadarMatch.clockDepth]; omega
  have eq (s : ℝ) (hs : Bath (Stage2.history s)) :
      Receiver.watch (pulse p s) (clock p.r) p.L =
        Receiver.watch (PulseEntry.path j s) (clock p.r) p.L := by
    unfold Receiver.watch
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have u := Finset.mem_range.mp hk
    have z : depth j + 2*(k:ℤ) < depth (clock p.r) := by omega
    have c (b : History) (hb : Bath b) :=
      ((cone (a := source exampleLaunch (Real.pi/3) (tandem j)) (b := b)
        (cut := depth j) (free _ _ _) hb.free k (clock p.r)).2 z).2
    have a : (pulse p s (k+1)).chi (clock p.r) = (PulseEntry.path j s (k+1)).chi (clock p.r) :=
      (c _ (admissible majority hs)).trans (c _ hs).symm
    simp only [EntranceTiming.tickRate,V37CycleClockLoad.clock,V37CycleClockLoad.y,a]
  filter_upwards [environment,Receiver.clockRatio (ObserverAudit.stationShot j) (clock p.r)
    p.upstream quiet] with s h r
  unfold clockLoss
  rw [eq s h.1,eq 0 environment.self_of_nhds.1]
  have t : Receiver.watch (PulseEntry.path j s) (clock p.r) p.L /
      Receiver.watch (PulseEntry.path j 0) (clock p.r) p.L = 1 - relativeDent s 0 (clock p.r) := r
  rw [t,sub_sub_cancel]

def angle (s : ℝ) := heading p N p.f.a p.f.c s - heading p N p.f.d p.f.e s

/-- Exact weak-source coefficient of the alternative at a measurable cutoff.
The formula does not presume that a late or distant limit exists. -/
theorem readout (h : ∀ t, PulseFlyby.onPath p.f t → pos p N t) :
    Tendsto (fun s => angle p N s / clockLoss p s) (𝓝[≠] 0)
      (𝓝 (PulseFlyby.project p.f (dx p N) / InverseLight.g p)) := by
  have z : angle p N 0 = 0 := by simp [angle,heading,x,origin]
  have k : HasDerivAt (angle p N) (PulseFlyby.project p.f (dx p N)) 0 :=
    (headingRate p N _ _ (h _ (.inl rfl)) (h _ (.inr (.inl rfl)))).sub
      (headingRate p N _ _ (h _ (.inr (.inr (.inl rfl)))) (h _ (.inr (.inr (.inr rfl)))))
  have a := k.tendsto_slope_zero
  have d := ((measured_point_response 0).2.1 (clock p.r)).tendsto_slope_zero
  simp only [zero_add,z,Standard.zeroDent,sub_zero,smul_eq_mul] at a d
  apply (a.div d (InverseLight.positive p).ne').congr'
  filter_upwards [self_mem_nhdsWithin,(clockLaw p).filter_mono nhdsWithin_le_nhds] with s hs hw
  rw [hw]
  exact mul_div_mul_left _ _ (inv_ne_zero (show s ≠ 0 from hs))

#print axioms clockLaw
#print axioms readout

end LightDeflection.CubeBath
