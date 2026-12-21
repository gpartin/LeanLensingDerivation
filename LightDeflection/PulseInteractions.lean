import LightDeflection.PulseOverlap
import LightDeflection.EncounterForce
noncomputable section
namespace LightDeflection.PulseInteractions
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.PulseWake (control odd)
open LightDeflection.PulseSlice (forwardRatio skewPart)
open LightDeflection.Joint
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1200000

/-- Source derivatives at zero with the launch held fixed. -/
def Rate (q : ℝ → Q) (u : Q) : Prop :=
  (∀ i k, HasDerivAt (fun s => (q s).chi i k) (u.chi i k) 0) ∧
  (∀ i k, HasDerivAt (fun s => (q s).psi i k) (u.psi i k) 0)

def dTurn (i : CubicSite) := -(Matter.H * (R1 i + matterSlope i) / 2)
def dRotor (i : CubicSite) : ℂ :=
  ↑(dTurn i) + ↑((-Matter.C * dTurn i)/Matter.S) * Complex.I

theorem rotor (i : CubicSite) : HasDerivAt (Matter.tuned i) (dRotor i) 0 := by
  have r : HasDerivAt (fun s => rad s i ^ 2) (R1 i) 0 :=
    (regRate i).congr_of_eventuallyEq (normReg i).symm
  have a : HasDerivAt (Matter.turn i) (dTurn i) 0 :=
    (((r.add (PulseResponse.densityRate i)).const_mul Matter.H).div_const 2).const_sub 1
  have e : 1 - Matter.turn i 0 ^ 2 ≠ 0 := by
    rw [Matter.turnZero,Matter.sinLaw]; linarith [Matter.rangeU.1]
  have b : HasDerivAt (Matter.pitch i) ((-Matter.C*dTurn i)/Matter.S) 0 := by
    convert (((a.pow 2).const_sub 1).sqrt e) using 1
    · rfl
    · rw [Pi.pow_apply,Matter.turnZero,Matter.sinLaw]
      unfold Matter.S
      ring
  apply (a.ofReal_comp.add (b.ofReal_comp.mul_const Complex.I)).congr_of_eventuallyEq
  filter_upwards with s
  exact (Complex.re_add_im (Matter.tuned i s)).symm

def seedP (i : CubicSite) (n : ℕ) : ℂ :=
  (n * Matter.tuned i 0 ^ (n-1) * dRotor i) * ↑(Real.sqrt (pop 0 i)) +
  Matter.tuned i 0 ^ n * ↑(matterSlope i / (2*Real.sqrt (pop 0 i)))

theorem psiSeed (i : CubicSite) (n : ℕ) :
    HasDerivAt (fun s => (Stage2.history s n).psi i 2) (seedP i n) 0 := by
  have a := ((PulseResponse.densityRate i).sqrt (Matter.popPositive i).self_of_nhds.ne').ofReal_comp
  apply (((rotor i).pow n).mul a).congr_of_eventuallyEq
  exact Matter.bathMatter i n

def seed (j : CubicSite) (n : ℕ) : Q :=
  ⟨fun i k => if depth i ≤ depth j then 0 else if k = 2 then seedP i n else 0,
   fun i k => if depth i ≤ depth j then 0 else
     V2.clockAmplitude 1 (1/19) K n * (↑(-c19SliceKernel i) * haloDirection k)⟩

def frame (j : CubicSite) (n : ℕ) (s : ℝ) := lit (setup j) s n

theorem seedLaw (j : CubicSite) (n : ℕ) (h : n ≤ 1) : Rate (frame j n) (seed j n) := by
  have ini (s : ℝ) : frame j n s =
      Dynamic.join (depth j) (prepared exampleLaunch (Real.pi/3) (tandem j) n) (Stage2.history s n) := by
    interval_cases n <;> rfl
  constructor <;> intro i k <;> simp only [ini,Dynamic.join,seed]
  · by_cases e : depth i ≤ depth j
    · simp only [e,ite_true]; exact hasDerivAt_const _ _
    simp only [e,ite_false]
    have r : HasDerivAt (fun s => rad s i) (-c19SliceKernel i) 0 := by
      simpa using! (((hasDerivAt_id' (0:ℝ)).mul_const (c19SliceKernel i)).const_sub χref)
    exact (r.ofReal_comp.mul_const (haloDirection k)).const_mul _
  · by_cases e : depth i ≤ depth j
    · simp only [e,ite_true]; exact hasDerivAt_const _ _
    simp only [e,ite_false]
    have m (s : ℝ) := gravityAxial s n i
    fin_cases k
    · simp only [Fin.zero_eta,Fin.isValue,(m _).2.2.1]
      exact hasDerivAt_const _ _
    · simp only [Fin.isValue,Fin.reduceFinMk,(m _).2.2.2]
      exact hasDerivAt_const _ _
    · exact psiSeed i n

def rho (v u : C3) := ∑ k, 2*dotR (v k) (u k)

theorem densityLaw {f : ℝ → C3} {u : C3} (h : ∀ k, HasDerivAt (fun s => f s k) (u k) 0) :
    HasDerivAt (fun s => density (f s)) (rho (f 0) u) 0 := by
  simpa [density,Fin.sum_univ_succ,add_assoc,rho] using!
    HasDerivAt.fun_sum (u:=Finset.univ) (fun k _ => squaredResponse (h k))

def springWell (v u : C3) :=
  3*(5*(density v-361)^4 * rho v u)/19^8

theorem wellLaw {q : ℝ → Q} {u : Q} (h : Rate q u) (i : CubicSite) :
    HasDerivAt (fun s => Stage2.w (density ((q s).chi i))) (springWell ((q 0).chi i) (u.chi i)) 0 := by
  have r : regular q := ⟨fun l k => (h.1 l k).differentiableAt,fun l k => (h.2 l k).differentiableAt⟩
  have e : EmptyFar.tangent q = u.chi := by
    funext l k; exact (h.1 l k).deriv
  have a := EmptyFar.rateLaw r i
  unfold EmptyFar.wellRate at a
  rw [e] at a
  convert a using 1
  funext s
  norm_num [Stage2.w,EmptyFar.well]
  rfl

def dW (q u : Q) (i : CubicSite) (k : Fin 3) :=
  wedge (u.chi i) (q.psi i) k + wedge (q.chi i) (u.psi i) k

theorem wedgeLaw {q : ℝ → Q} {u : Q} (h : Rate q u) (i : CubicSite) (k : Fin 3) :
    HasDerivAt (fun s => W (q s) i k) (dW (q 0) u i k) 0 := by
  have a (b c : Fin 3) := ((h.1 i b).fun_mul (h.2 i c)).fun_sub
    ((h.1 i c).fun_mul (h.2 i b))
  fin_cases k
  · convert a 0 1 using 1 <;> simp [W,dW,wedge]; ring
  · convert a 0 2 using 1 <;> simp [W,dW,wedge]; ring
  · convert a 1 2 using 1 <;> simp [W,dW,wedge]; ring

theorem lapLaw {f : ℝ → CubicSite → C3} {u : CubicSite → C3}
    (h : ∀ i k, HasDerivAt (fun s => f s i k) (u i k) 0) (i : CubicSite) (k : Fin 3) :
    HasDerivAt (fun s => lap (f s) i k) (lap u i k) 0 :=
  HasDerivAt.fun_sum (u:=Finset.univ) fun d _ =>
    ((h i k).fun_sub (h (nb i d) k)).const_mul (c19Weight d:ℂ)

theorem adjLaw {a g : ℝ → C3} {u v : C3}
    (p : ∀ k, HasDerivAt (fun s => a s k) (u k) 0)
    (r : ∀ k, HasDerivAt (fun s => g s k) (v k) 0) (k : Fin 3) :
    HasDerivAt (fun s => adj (a s) (g s) k) (adj u (g 0) k + adj (a 0) v k) 0 := by
  fin_cases k
  · convert (((p 1).star.neg.fun_mul (r 0)).fun_sub ((p 2).star.fun_mul (r 1))) using 1
    · rfl
    · simp [adj]; ring
  · convert (((p 0).star.fun_mul (r 0)).fun_sub ((p 2).star.fun_mul (r 2))) using 1
    · rfl
    · simp [adj]; ring
  · convert (((p 0).star.fun_mul (r 1)).fun_add ((p 1).star.fun_mul (r 2))) using 1
    · rfl
    · simp [adj]; ring

def kickPsi (q u : Q) (i : CubicSite) (k : Fin 3) :=
  ↑(-(rho (q.chi i) (u.chi i) + rho (q.psi i) (u.psi i))) * q.psi i k +
  ↑(-(density (q.chi i) + density (q.psi i))) * u.psi i k +
  ((-2/361:ℝ):ℂ)*(adj (u.chi i) (lap (W q) i) k + adj (q.chi i) (lap (dW q u) i) k)

def kickChi (q u : Q) (i : CubicSite) (k : Fin 3) :=
  ↑(-(rho (q.psi i) (u.psi i) + springWell (q.chi i) (u.chi i))) * q.chi i k +
  ↑(-(density (q.psi i) + Stage2.w (density (q.chi i)))) * u.chi i k +
  (((2/361:ℝ):ℂ)*(adj (u.psi i) (lap (W q) i) k + adj (q.psi i) (lap (dW q u) i) k)
    + ((-2:ℝ):ℂ)*lap u.chi i k)

def nextRate (q x u : Q) : Q :=
  ⟨fun i => advanceRow Wave.tick (x.psi i) (u.psi i) (kickPsi q u i),
   fun i => advanceRow Wave.tick (x.chi i) (u.chi i) (kickChi q u i)⟩

theorem chain {p q : ℝ → Q} {x u : Q} (a : Rate p x) (b : Rate q u) :
    Rate (fun s => advance Wave.tick (p s) (q s)) (nextRate (q 0) x u) := by
  have g := lapLaw (f:=fun s => W (q s)) (wedgeLaw b)
  have l := lapLaw (f:=fun s => (q s).chi) b.1
  have c (i) := densityLaw (f:=fun s => (q s).chi i) (b.1 i)
  have t (i) := densityLaw (f:=fun s => (q s).psi i) (b.2 i)
  constructor
  · intro i k
    have m := adjLaw (a:=fun s => (q s).psi i) (g:=fun s => lap (W (q s)) i)
      (b.2 i) (g i) k
    have r := (((t i).fun_add (wellLaw b i)).neg.ofReal_comp.fun_mul (b.1 i k)).fun_add
      ((m.const_mul ((2/361:ℝ):ℂ)).fun_add ((l i k).const_mul ((-2:ℝ):ℂ)))
    have v := (((b.1 i k).const_mul 2).fun_sub (a.1 i k)).fun_add (r.const_mul ((Wave.tick:ℂ)^2))
    simpa only [advance,nextRate,advanceRow,kickC,kickChi,c3Add,c3ScaleReal,Stage2.w,
      show (19:ℝ)^2 = 361 by norm_num,Pi.neg_apply] using! v
  · intro i k
    have m := adjLaw (a:=fun s => (q s).chi i) (g:=fun s => lap (W (q s)) i)
      (b.1 i) (g i) k
    have r := (((c i).fun_add (t i)).neg.ofReal_comp.fun_mul (b.2 i k)).fun_add
      (m.const_mul ((-2/361:ℝ):ℂ))
    exact (((b.2 i k).const_mul 2).fun_sub (a.2 i k)).fun_add (r.const_mul ((Wave.tick:ℂ)^2))

/-- The source derivative follows the unperturbed native history. -/
def rates (j : CubicSite) : ℕ → Q
  | 0 => seed j 0
  | 1 => seed j 1
  | n+2 => nextRate (control j (n+1)) (rates j n) (rates j (n+1))

theorem native (j : CubicSite) (n : ℕ) : Rate (frame j n) (rates j n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact seedLaw j 0 (by decide)
  | one => exact seedLaw j 1 le_rfl
  | more n a b =>
    have e : frame j (n+2) = fun s => advance Wave.tick (frame j n s) (frame j (n+1) s) := by
      funext s
      have f : Stage1.FreelyEvolves Wave.tick (lit (setup j) s) := launched _ _ _ _ _
      exact forced f n
    rw [e,rates]
    exact chain a b

def skew (j : CubicSite) (f : CubicSite → ℂ) (i : CubicSite) :=
  (f i - f (mirror (lateral j) i))/2

def dWeight (q u : Q) (i : CubicSite) :=
  -(rho (q.psi i) (u.psi i) + springWell (q.chi i) (u.chi i))/361

def dBonds (q u : Q) (i : CubicSite) :=
  (2 * ∑ d : C19Neighbor, (c19Weight d:ℂ)*u.chi (nb i d) 0 -
    (2*star (u.psi i 2)*lap (W q) i 1 + 2*star (q.psi i 2)*lap (dW q u) i 1)/361)/361

theorem weightLaw {q : ℝ → Q} {u : Q} (h : Rate q u) (i : CubicSite) :
    HasDerivAt (fun s => PulseRegulation.weight (q s) i) (dWeight (q 0) u i) 0 := by
  have p := densityLaw (f:=fun s => (q s).psi i) (h.2 i)
  have d := ((((p.const_add 48).fun_add (wellLaw h i)).div_const 361).const_sub 2)
  rw [dWeight,neg_div]
  exact d

theorem bondsLaw {q : ℝ → Q} {u : Q} (h : Rate q u) (i : CubicSite) :
    HasDerivAt (fun s => PulseRegulation.bonds (q s) i) (dBonds (q 0) u i) 0 := by
  have z := lapLaw (f:=fun s => W (q s)) (wedgeLaw h) i 1
  have a := (((h.2 i 2).star.const_mul 2).fun_mul z).div_const 361
  have b := HasDerivAt.fun_sum (u:=Finset.univ) (fun d : C19Neighbor =>
    fun _ => (h.1 (nb i d) 0).const_mul (c19Weight d:ℂ))
  exact (((b.const_mul 2).fun_sub a).div_const 361)

def B (j : CubicSite) := PulseRegulation.bonds (control j 3)
def db (j : CubicSite) := skew j (dBonds (control j 3) (rates j 3))
def dw (j : CubicSite) := skew j (fun i => (dWeight (control j 3) (rates j 3) i : ℂ))
def dy (j : CubicSite) (n : ℕ) := skew j (fun i => (rates j n).chi i 0)
def wave3 (j i : CubicSite) := (control j 3).chi i 0

theorem actual (j i : CubicSite) (n : ℕ) : odd j n i = dy j n i :=
  (PulseSlice.response j i n).unique
    ((((native j n).1 i 0).sub ((native j n).1 (mirror (lateral j) i) 0)).div_const 2)

theorem derivativeStep (j i : CubicSite) (h : depth j+3 ≤ depth i) :
    let q := control j 3
    let u := rates j 3
    (rates j 4).chi i 0 =
      (dWeight q u i : ℂ)*wave3 j i + (PulseRegulation.A j i:ℂ)*u.chi i 0 + dBonds q u i := by
  have a := native j 3
  apply ((native j 4).1 i 0).unique
  apply (((weightLaw a i).ofReal_comp.fun_mul (a.1 i 0)).fun_add (bondsLaw a i)).congr_of_eventuallyEq
  filter_upwards with s
  exact PulseRegulation.update j i s h

theorem combined (j i : CubicSite) (h : depth j+3 ≤ depth i) :
    odd j 4 i = (PulseRegulation.A j i:ℂ)*dy j 3 i + dw j i * wave3 j i + db j i := by
  have z : wave3 j (mirror (lateral j) i) = wave3 j i := (PulseRegulation.symmetry j i).2
  rw [actual]
  unfold dy db dw skew
  dsimp only
  rw [derivativeStep j i h,derivativeStep j (mirror (lateral j) i) (by rwa [sameDepth]),
    z,(PulseRegulation.symmetry j i).1]
  ring

def carried (j i : CubicSite) :=
  (PulseRegulation.A j i:ℂ) * dy j 3 i - (PulseRegulation.half j i:ℂ)*wave3 j i /361
def extra (j i : CubicSite) :=
  db j i + (dw j i + (PulseRegulation.half j i:ℂ)/361)*wave3 j i
def output (j i : CubicSite) := (PulseRegulation.A j i:ℂ)*wave3 j i + B j i

theorem split (j i : CubicSite) (h : depth j+3 ≤ depth i) :
    PulseRegulation.change j i = extra j i ∧ odd j 4 i = carried j i + extra j i := by
  have b : odd j 4 i = carried j i + extra j i := by
    rw [combined j i h,carried,extra]
    ring
  have a : odd j 4 i = carried j i + PulseRegulation.change j i := by
    rw [PulseRegulation.oddUpdate j i h,actual j i 3]
    rfl
  exact ⟨add_left_cancel (a.symm.trans b),b⟩

def third (j i : CubicSite) :=
  dotR (B j i) (carried j i) + dotR (output j i) (extra j i)

theorem thirdLaw (j i : CubicSite) (h : depth i = depth j+3) :
    PulseRegulation.interaction j i = third j i := by
  obtain ⟨a,b⟩ := split j i h.ge
  have d (x y z : ℂ) : dotR (x+y) z = dotR x z + dotR y z := by
    simp [dotR,add_mul]
  have r (x y z : ℂ) : dotR x (y+z) = dotR x y + dotR x z := by
    simp [dotR,mul_add]
  rw [PulseRegulation.interaction,a,b,third,output,d,PulseWake.scale,r]
  change dotR (B j i) _ + dotR (B j i) _ + PulseRegulation.A j i *
    dotR (wave3 j i) _ = _
  ring

def fourth (j i : CubicSite) := dotR (B j i) (db j i)

theorem fourthLaw (j i : CubicSite) (h : depth i = depth j+4) :
    arm (lateral j) i * PulseSlice.contrast j i = arm (lateral j) i * fourth j i := by
  by_cases s : lateral i = lateral j
  · simp [arm,s]
  have a : wave3 j i = 0 := (PulseFront.outside j i 2 0 (by
    have k := abs_pos.mpr (sub_ne_zero.mpr s)
    norm_num [PulseFront.tip];omega) 2 le_rfl).2
  have b : dy j 3 i = 0 := (actual j i 3).symm.trans
    (PulsePhase.axialZero j i 2 (by norm_num [PulseFront.tip];omega))
  have e : launchField j 0 4 i = B j i := by
    have u : launchField j 0 4 i = output j i :=
      PulseRegulation.update j i 0 (by omega)
    rw [u,output,a,mul_zero,zero_add]
  rw [PulseSlice.contrast,e,combined j i (by omega),a,b,mul_zero,mul_zero,zero_add,zero_add]
  rfl

def pairTerm (q : Q) (i : CubicSite) := q.chi i 2 * q.psi i 0
def pairRate (q u : Q) (i : CubicSite) := u.chi i 2 * q.psi i 0 + q.chi i 2 * u.psi i 0

def pool (v : CubicSite → ℂ) (i : CubicSite) :=
  ∑ d : C19Neighbor, (c19Weight d:ℂ)*v (nb i d)

def phaseRate (j : CubicSite) := skew j (fun i => (rates j 3).psi i 2)
def pairOdd (j : CubicSite) := skew j (pairRate (control j 3) (rates j 3))

theorem pairLaw (j i : CubicSite) :
    HasDerivAt (fun s => pairTerm (frame j 3 s) i) (pairRate (control j 3) (rates j 3) i) 0 :=
  ((native j 3).1 i 2).fun_mul ((native j 3).2 i 0)

theorem inactive (j i : CubicSite) (h : depth j+4 ≤ depth i) (m : lateral i ≠ lateral j)
    (s : ℝ) : (frame j 3 s).psi i 0 = 0 := by
  have off : i ∉ reach (tandem j) 2 := by
    intro e
    have t := narrow j e
    have := abs_pos.mpr (sub_ne_zero.mpr m)
    norm_num at t;omega
  have b := (Dynamic.compact exampleLaunch (Real.pi/3) (tandem j) (depth j) s 2 i off).2
  exact (congrFun b.1 0).trans (Dynamic.dark exampleLaunch (Real.pi/3) (depth j) s 3 i).2.2.1

theorem pairZero (j i : CubicSite) (h : depth j+4 ≤ depth i) : pairOdd j i = 0 := by
  by_cases m : lateral i = lateral j
  · simp [pairOdd,skew,fixedMirror m]
  have zero (l : CubicSite) (d : depth j+4 ≤ depth l) (e : lateral l ≠ lateral j) :
      pairRate (control j 3) (rates j 3) l = 0 := by
    have a := pairLaw j l
    have b : (fun s => pairTerm (frame j 3 s) l) = fun _ : ℝ => (0:ℂ) := by
      funext s
      rw [pairTerm,inactive j l d e s,mul_zero]
    rw [b] at a
    exact a.unique (hasDerivAt_const _ _)
  have a : lateral (mirror (lateral j) i) ≠ lateral j := by
    simp [lateral,mirror] at m ⊢; omega
  rw [pairOdd,skew,zero i h m,zero _ (by rwa [sameDepth]) a,sub_self,zero_div]

theorem mirrorPool (j i : CubicSite) (v : CubicSite → ℂ) :
    skew j (pool v) i = pool (skew j v) i := by
  let g (d : C19Neighbor) := (c19Weight d:ℂ)*v (nb (mirror (lateral j) i) d)
  have r : ∑ d, g d = ∑ d, g (flipDir d) :=
    (Fintype.sum_equiv flipDir _ _ (fun _ => rfl)).symm
  unfold g at r
  unfold skew pool
  rw [r,← Finset.sum_sub_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d _
  rw [keepWeight,← mirroredNeighbor]
  ring

theorem single (j i : CubicSite) (h : depth j+5 ≤ depth i) :
    skew j (pool (pairRate (control j 3) (rates j 3))) i = pairOdd j (back i) := by
  rw [mirrorPool,pool,Finset.sum_eq_single (14:C19Neighbor)]
  · rw [show c19Weight 14 = 1 by norm_num [c19Weight],Complex.ofReal_one,one_mul]; rfl
  · intro d _ hd
    have l : depth j+4 ≤ depth (nb i d) := by
      rw [stepDepth];have := (Dynamic.bounds d).2.2 hd;omega
    exact mul_eq_zero_of_right _ (pairZero j _ l)
  · simp

theorem symmetric (j i : CubicSite) :
    (control j 3).psi (mirror (lateral j) i) = (control j 3).psi i ∧
    (control j 3).chi (mirror (lateral j) i) = (control j 3).chi i := by
  have e := packetMirror exampleLaunch (Real.pi/3) (tandem j) (depth j)
    (s:=0) (b:=lateral j) (Or.inr rfl) 3
  rw [tandemSymmetry] at e
  change control j 3 = viewed (lateral j) (control j 3) at e
  have a := congrArg (fun q : Q => q.psi i) e.symm
  have b := congrArg (fun q : Q => q.chi i) e.symm
  simp only [viewed,Function.comp_apply] at a b
  exact ⟨a,b⟩

theorem poolControl (j i : CubicSite) :
    pool (pairTerm (control j 3)) (mirror (lateral j) i) = pool (pairTerm (control j 3)) i := by
  have a : skew j (pool (pairTerm (control j 3))) i = 0 := by
    rw [mirrorPool,pool]
    apply Finset.sum_eq_zero
    intro d _
    simp only [skew,pairTerm,(symmetric j (nb i d)).1,(symmetric j (nb i d)).2,
      sub_self,zero_div,mul_zero]
  exact (sub_eq_zero.mp ((div_eq_zero_iff.mp a).resolve_right (by norm_num))).symm

def tRate (q u : Q) (i : CubicSite) :=
  Dynamic.gain * ((star (u.psi i 2) * pool (pairTerm q) i +
    star (q.psi i 2) * pool (pairRate q u) i)/361)

theorem productLaw (j i : CubicSite) :
    HasDerivAt (PulseOverlap.transverse j i) (tRate (control j 3) (rates j 3) i) 0 := by
  have a : HasDerivAt (fun s => pool (pairTerm (frame j 3 s)) i)
      (pool (pairRate (control j 3) (rates j 3)) i) 0 :=
    HasDerivAt.fun_sum (u:=Finset.univ) fun d _ =>
      (pairLaw j (nb i d)).const_mul (c19Weight d:ℂ)
  apply (((((native j 3).2 i 2).star.fun_mul a).div_const 361).const_mul Dynamic.gain).congr_of_eventuallyEq
  filter_upwards with s
  simp only [PulseOverlap.transverse,pool,pairTerm,frame]
  apply congrArg (Dynamic.gain * ·)
  rw [Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d _
  ring

def fifth (j i : CubicSite) := Dynamic.gain *
  ((star (phaseRate j i) * pool (pairTerm (control j 3)) i +
    star ((control j 3).psi i 2) * pairOdd j (back i))/361)

theorem fifthLaw (j i : CubicSite) (h : depth i = depth j+5) :
    PulseOverlap.residual j i = fifth j i := by
  have a : HasDerivAt (skewPart j (PulseOverlap.transverse j) i)
      (skew j (tRate (control j 3) (rates j 3)) i) 0 :=
    ((productLaw j i).sub (productLaw j (mirror (lateral j) i))).div_const 2
  rw [PulseOverlap.residual,a.deriv,fifth,← single j i h.ge]
  simp only [skew,tRate,phaseRate,poolControl j i,(symmetric j i).1,star_div₀,star_sub,
    Complex.star_def,map_ofNat]
  ring

/-- The two projections of the transverse response share the very same input. -/
def multiplier (j : CubicSite) := 9*(1+forwardRatio j)
def sample (j i : CubicSite) :=
  (multiplier j:ℂ)*launchField j 0 4 i - ((5/4:ℝ):ℂ)*PulseOverlap.z j i

def read (j : CubicSite) (n : ℤ) (f : CubicSite → ℝ) :=
  PulseSlice.layer j (depth j+n) f

theorem three (j : CubicSite) :
    PulseRegulation.bondsLayer j = read j 3 (third j) ∧
    PulseSlice.band j 4 = read j 4 (fourth j) ∧
    -5/4 * PulseOverlap.incident j (PulseOverlap.residual j) +
      multiplier j * PulseOverlap.received j (PulseOverlap.residual j) =
      read j 5 (fun i => dotR (sample j i) (fifth j i)) := by
  unfold PulseRegulation.bondsLayer PulseSlice.band PulseOverlap.incident PulseOverlap.received
    read PulseSlice.layer
  refine ⟨?_,?_,?_⟩
  · apply Finset.sum_congr rfl
    intro i _
    split
    · next h => rw [thirdLaw j i h]
    · rfl
  · apply Finset.sum_congr rfl
    intro i _
    split
    · next h => exact fourthLaw j i h
    · rfl
  · rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split
    · next h =>
      have e (u v w : ℂ) : dotR (u-v) w = dotR u w - dotR v w := by
        simp [dotR,sub_mul]
      simp only [fifthLaw j i h,sample,e,PulseWake.scale]
      ring
    · ring

def total (j : CubicSite) := read j 3 (third j) + (9-forwardRatio j)*read j 4 (fourth j) +
  read j 5 (fun i => dotR (sample j i) (fifth j i))

theorem exactTotal (j : CubicSite) : PulseOverlap.remainder j = total j := by
  obtain ⟨a,b,c⟩ := three j
  rw [PulseOverlap.remainder,a,b,total,← c,multiplier]
  ring

theorem direction (j : CubicSite) (far : depth j+6 < 0) (ω : ℝ) :
    Joint.slopeAt (PulseTail.tandemShot j 3) ω (PulseRecord.span j) < 0 ↔
      0 < PulseOverlap.balance j (forwardRatio j) + total j := by
  rw [PulseOverlap.direction j far,exactTotal]
  constructor <;> intro h <;> linarith

theorem absolute (u v : ℂ) : |dotR u v| ≤ ‖u‖ * ‖v‖ := by
  simpa only [dotR,norm_mul,norm_star] using Complex.abs_re_le_norm (u*star v)

def cost3 (j i : CubicSite) :=
  ‖B j i‖ * ‖carried j i‖ + ‖output j i‖ * ‖extra j i‖
def cost4 (j i : CubicSite) := ‖B j i‖ * ‖db j i‖

theorem initialBounds (j i : CubicSite) :
    |third j i| ≤ cost3 j i ∧ |fourth j i| ≤ cost4 j i :=
  ⟨(abs_add_le _ _).trans (add_le_add (absolute _ _) (absolute _ _)),absolute _ _⟩

theorem geometry (j i : CubicSite) (h : depth i = depth j+5) :
    ∑ d : C19Neighbor, c19Weight d * ‖wave3 j (nb i d)‖ = 3/2 * ‖PulseOverlap.z j i‖ := by
  have e (l : CubicSite) (a : depth j+3 ≤ depth l) :
      ‖wave3 j l‖ = PulseWake.shape j l * ‖launchGain j‖ := by
    change ‖launchField j 0 3 l‖ = _
    rw [PulseWake.aligned a,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (PulseWake.positiveShape _ _)]
  have r : PulseOverlap.z j i = wave3 j (back i) := rfl
  rw [r,e _ (by rw [retreat,h];omega),← mul_assoc,← PulseSlice.ratio j i h,
    PulseWake.totalShape,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  rw [e _ (PulseWake.deepNeighbor h.ge d),mul_assoc]

theorem poolBound (j i : CubicSite) (h : depth i = depth j+5) :
    ‖pool (pairTerm (control j 3)) i‖ ≤ 11.58 * ‖PulseOverlap.z j i‖ := by
  have e : 11.58 * ‖PulseOverlap.z j i‖ = 7.72 *
      (∑ d : C19Neighbor, c19Weight d * ‖wave3 j (nb i d)‖) := by rw [geometry j i h];ring
  rw [e,Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro d _
  have k := PulseWake.deepNeighbor h.ge d
  have a := (PulseRegulation.axis j (nb i d) k).2.2
  have b := PulseWake.transverse j (nb i d) k
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (wPos d).le,pairTerm,norm_mul]
  unfold wave3
  rw [mul_left_comm (7.72:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (wPos d).le
  linarith only [mul_le_mul a b (norm_nonneg _) (by norm_num)]

def tBound (j i : CubicSite) :=
  2/361 * ((‖phaseRate j i‖ * (11.58 * ‖PulseOverlap.z j i‖) +
    8 * ‖pairOdd j (back i)‖)/361)

theorem transverseBound (j i : CubicSite) (h : depth i = depth j+5) :
    ‖fifth j i‖ ≤ tBound j i := by
  have b : ‖(control j 3).psi i 2‖ ≤ 8 := by
    rw [(PulseRegulation.axis j i (by omega)).1]
    exact Stability.bathCap 3 i
  rw [fifth,norm_mul,gainNorm,norm_div,tBound,show ‖(361:ℂ)‖ = (361:ℝ) by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_star,norm_mul,norm_star]
  exact add_le_add (mul_le_mul_of_nonneg_left (poolBound j i h) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right b (norm_nonneg _))

/-- Combine the two projections before taking any absolute values. -/
def gap (j : CubicSite) := multiplier j * (3/361) - 5/4
def spread (j : CubicSite) := multiplier j * (136/361) * (3/361)
def cost5 (j i : CubicSite) :=
  ((|gap j| + spread j) * ‖PulseOverlap.z j i‖) * tBound j i

theorem combinedWeight (j i : CubicSite) (h : depth i = depth j+5) :
    sample j i = (gap j:ℂ) * PulseOverlap.z j i -
      (multiplier j:ℂ)*PulseWake.areaTerm j i := by
  rw [sample,PulseWake.splitForce j i h.ge,PulseOverlap.shape j i h,gap]
  push_cast
  ring

theorem combineFirst (j : CubicSite) :
    |gap j| + spread j < 5/4 + multiplier j * (3/361) + spread j := by
  have b : 0 < multiplier j := by
    unfold multiplier;linarith only [PulseSlice.denominators j]
  unfold gap
  apply add_lt_add_left
  exact abs_lt.mpr (by constructor <;> linarith)

theorem fifthBound (j i : CubicSite) (h : depth i = depth j+5) :
    |dotR (sample j i) (fifth j i)| ≤ cost5 j i := by
  have b : 0 < multiplier j := by
    unfold multiplier;linarith only [PulseSlice.denominators j]
  have a := PulseWake.areaCap (j:=j) (i:=i) h.ge
  rw [PulseOverlap.shape j i h,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ)<3/361)] at a
  have u : ‖sample j i‖ ≤ (|gap j| + spread j) * ‖PulseOverlap.z j i‖ := by
    rw [combinedWeight j i h,add_mul]
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos b]
    unfold spread
    linarith only [mul_le_mul_of_nonneg_left a b.le]
  exact (absolute _ _).trans (mul_le_mul u (transverseBound j i h) (norm_nonneg _) ((norm_nonneg _).trans u))

def cost (j : CubicSite) (n : ℤ) (f : CubicSite → ℝ) :=
  ∑ i ∈ PulseFront.screen j 3, if depth i = depth j+n then |arm (lateral j) i| * f i else 0

theorem estimate (j : CubicSite) (n : ℤ) (f g : CubicSite → ℝ)
    (h : ∀ i, depth i = depth j+n → |f i| ≤ g i) : |read j n f| ≤ cost j n g := by
  unfold read PulseSlice.layer cost
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  split
  · next e =>
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h i e) (abs_nonneg _)
  · simp

def limit (j : CubicSite) := cost j 3 (cost3 j) +
  |9-forwardRatio j| * cost j 4 (cost4 j) + cost j 5 (cost5 j)

theorem combinedBound (j : CubicSite) : |PulseOverlap.remainder j| ≤ limit j := by
  rw [exactTotal,total,limit]
  apply (abs_add_le _ _).trans
  apply add_le_add _ (estimate j 5 _ _ (fifthBound j))
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact add_le_add (estimate j 3 _ _ (fun i _ => (initialBounds j i).1))
    (mul_le_mul_of_nonneg_left (estimate j 4 _ _ (fun i _ => (initialBounds j i).2)) (abs_nonneg _))

theorem necessary (j : CubicSite) (hj : 0 < lateral j) (far : depth j+6 < 0) (ω : ℝ)
    (r : forwardRatio j ≤ 7)
    (turn : Joint.slopeAt (PulseTail.tandemShot j 3) ω (PulseRecord.span j) < 0) :
    0.008 * (-PulseSlice.old j) < limit j :=
  (PulseOverlap.requirement j hj far ω r turn).trans_le
    ((le_abs_self _).trans (combinedBound j))

/-- A second derivation of the complete sign test directly from the two
detectors. Only the first three off-axis strips at most are needed. -/
def lastWave (j i : CubicSite) :=
  (PulseSlice.factor:ℂ) * (Dynamic.gain * dy j 3 (back i)) +
    PulseOverlap.signal j i - fifth j i

def row3 (j i : CubicSite) := dotR (output j i) (carried j i + extra j i)
def row5 (j i : CubicSite) :=
  dotR (launchField j 0 4 i) (dy j 3 (back i)) +
  dotR (PulseOverlap.z j i) (dy j 3 (back i)) - dotR (sample j i) (lastWave j i)

theorem raw (j : CubicSite) (far : depth j+6 < 0) :
    PulseRecord.known j + PulseRecord.lastChange j =
      read j 3 (row3 j) + (9-forwardRatio j)*read j 4 (fourth j) + read j 5 (row5 j) := by
  have a : read j 3 (row3 j) = PulseSlice.band j 3 := by
    unfold read PulseSlice.band PulseSlice.layer
    apply Finset.sum_congr rfl
    intro i _
    split
    · next h =>
      have x : launchField j 0 4 i = output j i := PulseRegulation.update j i 0 h.ge
      simp only [PulseSlice.contrast,row3,x,(split j i h.ge).2]
    · rfl
  have b : PulseSlice.mix j (odd j 4) = 5/4 * PulseOverlap.incident j (odd j 4) := by
    unfold PulseSlice.mix PulseWake.moment Flyby.plane PulseOverlap.incident PulseSlice.layer
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    split
    · next h => exact PulseOverlap.mixRow j i h _
    · next h =>
      rcases lt_or_gt_of_ne h with l|g
      · simp [not_le.mpr l]
      · have off : odd j 4 i = 0 := PulsePhase.axialZero j i 3 (by norm_num [PulseFront.tip];omega)
        simp [PulseSlice.mixBond,off,dotR]
  have c : read j 5 (row5 j) = PulseSlice.inside j + PulseSlice.old j +
      5/4 * PulseOverlap.incident j (odd j 4) - multiplier j * PulseSlice.band j 5 := by
    rw [PulseSlice.interior,PulseSlice.oldLayer]
    unfold read PulseSlice.band PulseOverlap.incident PulseSlice.layer
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split
    · next h =>
      have e : odd j 4 i = lastWave j i := by
        rw [PulseOverlap.response j i h far,PulseSlice.feed,actual j (back i) 3,fifthLaw j i h]
        rfl
      have d (x y z : ℂ) : dotR (x-y) z = dotR x z - dotR y z := by simp [dotR,sub_mul]
      simp only [row5,sample,d,PulseWake.scale,PulseSlice.contrast,e,actual j (back i) 3,
        PulseOverlap.z]
      ring
    · ring
  have k : PulseRecord.known j = PulseSlice.inside j + PulseSlice.old j := rfl
  rw [a,← (three j).2.1,c,k,PulseRecord.lastChange,PulseSlice.lower,PulseSlice.upper,b]
  unfold multiplier forwardRatio
  ring

def strip (j : CubicSite) (n w : ℤ) (f : CubicSite → ℝ) :=
  ∑ i ∈ PulseFront.screen j 3, if depth i = depth j+n ∧ lateral i = lateral j-w then
    (w:ℝ) * (f (mirror (lateral j) i) - f i) else 0

theorem fold (j : CubicSite) (n : ℤ) (f : CubicSite → ℝ) :
    read j n f = ∑ i ∈ PulseFront.screen j 3,
      if depth i = depth j+n ∧ lateral i < lateral j then
        arm (lateral j) i * (f i - f (mirror (lateral j) i)) else 0 := by
  let lower := fun i => if depth i = depth j+n ∧ lateral i < lateral j then
      arm (lateral j) i * f i else 0
  let upper := fun i => if depth i = depth j+n ∧ lateral j < lateral i then
      arm (lateral j) i * f i else 0
  have a : read j n f = (∑ i ∈ PulseFront.screen j 3, lower i) +
      ∑ i ∈ PulseFront.screen j 3, upper i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold lower upper
    rcases lt_trichotomy (lateral i) (lateral j) with h|h|h
    · simp [h,not_lt.mpr h.le]
    · simp [arm,h]
    · simp [h,not_lt.mpr h.le]
  have b : (∑ i ∈ PulseFront.screen j 3, upper i) =
      ∑ i ∈ PulseFront.screen j 3, upper (mirror (lateral j) i) := by
    have sym : Dynamic.reflected (lateral j) (PulseFront.screen j 3) = PulseFront.screen j 3 :=
      OpticalReflection.screenSym (PulseTail.tandemShot j 3)
    conv_lhs => arg 1; rw [← sym]
    rw [Dynamic.reflected,Finset.sum_image (Function.Involutive.injective (twice _)).injOn]
  rw [a,b,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have e : lateral j < lateral (mirror (lateral j) i) ↔ lateral i < lateral j := by
    simp [lateral,mirror];omega
  unfold upper lower
  simp only [sameDepth,armFlip,e]
  split <;> ring

theorem support (j i : CubicSite) (h : depth j + 6 < |lateral i - lateral j| + depth i) :
    (depth i = depth j+3 → row3 j i = 0) ∧
    (depth i = depth j+4 → fourth j i = 0) ∧
    (depth i = depth j+5 → row5 j i = 0) := by
  have e : launchField j 0 4 i = 0 := (PulseFront.outside j i 3 0
    (by norm_num [PulseFront.tip];omega) 3 le_rfl).2
  refine ⟨?_,?_,?_⟩
  · intro k
    have x : launchField j 0 4 i = output j i := PulseRegulation.update j i 0 k.ge
    simp [row3,← x,e,dotR]
  · intro k
    have a : lateral i ≠ lateral j := by intro s;rw [s,sub_self,abs_zero] at h; omega
    have r := fourthLaw j i k
    have b : arm (lateral j) i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast a)
    exact (mul_left_cancel₀ b r.symm).trans (by simp [PulseSlice.contrast,e,dotR])
  · intro _
    have x : PulseOverlap.z j i = 0 := (PulseFront.outside j (back i) 2 0
      (by rw [PulseRegulation.backSide,retreat];norm_num [PulseFront.tip];omega) 2 le_rfl).2
    simp [row5,sample,x,e,dotR]

def test (j : CubicSite) :=
  (strip j 3 1 (row3 j) + strip j 3 2 (row3 j) + strip j 3 3 (row3 j)) +
    (9-forwardRatio j)*(strip j 4 1 (fourth j) + strip j 4 2 (fourth j)) +
    strip j 5 1 (row5 j)

theorem six (j : CubicSite) (far : depth j+6 < 0) :
    PulseRecord.known j + PulseRecord.lastChange j = test j := by
  have r3 : read j 3 (row3 j) = strip j 3 1 (row3 j) + strip j 3 2 (row3 j) + strip j 3 3 (row3 j) := by
    rw [fold]
    unfold strip
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : depth i = depth j+3
    · simp only [h,true_and]
      by_cases e1 : lateral i = lateral j-1
      · have a : arm (lateral j) i = -1 := by unfold arm; rw [e1];push_cast;ring
        simp only [a,e1]
        norm_num
      by_cases e2 : lateral i = lateral j-2
      · have a : arm (lateral j) i = -2 := by unfold arm; rw [e2];push_cast;ring
        simp only [a,e2]
        norm_num; ring
      by_cases e3 : lateral i = lateral j-3
      · have a : arm (lateral j) i = -3 := by unfold arm; rw [e3];push_cast;ring
        simp only [a,e3]
        norm_num; ring
      simp only [ite_eq_right e1,ite_eq_right e2,ite_eq_right e3,add_zero]
      split
      · next l =>
        have x := (support j i (by rw [abs_of_neg (sub_neg.mpr l)];omega)).1 h
        have d : lateral (mirror (lateral j) i) = 2*lateral j - lateral i := by
          simp [lateral,mirror];ring
        have y := (support j (mirror (lateral j) i)
          (by rw [sameDepth,d,abs_of_pos (by omega)];omega)).1 (by rwa [sameDepth])
        rw [x,y,sub_self,mul_zero]
      · rfl
    · simp [h]
  have r4 : read j 4 (fourth j) = strip j 4 1 (fourth j) + strip j 4 2 (fourth j) := by
    rw [fold]
    unfold strip
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : depth i = depth j+4
    · simp only [h,true_and]
      by_cases e1 : lateral i = lateral j-1
      · have a : arm (lateral j) i = -1 := by unfold arm; rw [e1];push_cast;ring
        simp only [a,e1]
        norm_num
      by_cases e2 : lateral i = lateral j-2
      · have a : arm (lateral j) i = -2 := by unfold arm; rw [e2];push_cast;ring
        simp only [a,e2]
        norm_num; ring
      simp only [ite_eq_right e1,ite_eq_right e2,add_zero]
      split
      · next l =>
        have x := (support j i (by rw [abs_of_neg (sub_neg.mpr l)];omega)).2.1 h
        have d : lateral (mirror (lateral j) i) = 2*lateral j - lateral i := by
          simp [lateral,mirror];ring
        have y := (support j (mirror (lateral j) i)
          (by rw [sameDepth,d,abs_of_pos (by omega)];omega)).2.1 (by rwa [sameDepth])
        rw [x,y,sub_self,mul_zero]
      · rfl
    · simp [h]
  have r5 : read j 5 (row5 j) = strip j 5 1 (row5 j) := by
    rw [fold]
    unfold strip
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : depth i = depth j+5
    · simp only [h,true_and]
      by_cases e1 : lateral i = lateral j-1
      · have a : arm (lateral j) i = -1 := by unfold arm; rw [e1];push_cast;ring
        simp only [a,e1]
        norm_num
      simp only [ite_eq_right e1]
      split
      · next l =>
        have x := (support j i (by rw [abs_of_neg (sub_neg.mpr l)];omega)).2.2 h
        have d : lateral (mirror (lateral j) i) = 2*lateral j - lateral i := by
          simp [lateral,mirror];ring
        have y := (support j (mirror (lateral j) i)
          (by rw [sameDepth,d,abs_of_pos (by omega)];omega)).2.2 (by rwa [sameDepth])
        rw [x,y,sub_self,mul_zero]
      · rfl
    · simp [h]
  rw [raw j far,r3,r4,r5,test]

theorem exactAngle (j : CubicSite) (far : depth j+6 < 0) (ω : ℝ) :
    Joint.slopeAt (PulseTail.tandemShot j 3) ω (PulseRecord.span j) =
      -(test j) / (2 * PulseFront.reading j 3 0 (depth j+5) mass *
        Flyby.separation (depth j+5) (depth j+6)) := by
  rw [PulseRecord.complete,six j far]

theorem inward (j : CubicSite) (far : depth j+6 < 0) (ω : ℝ) :
    Joint.slopeAt (PulseTail.tandemShot j 3) ω (PulseRecord.span j) < 0 ↔ 0 < test j := by
  rw [PulseRecord.turnTest,← six j far]
  constructor <;> intro h <;> linarith

end LightDeflection.PulseInteractions
