import LightDeflection.Stability
noncomputable section
namespace LightDeflection.PairReflection
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Matter
open LightDeflection.Passage LightDeflection.Joint
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1800000


/-- The actual pair is centered one lateral label beyond its inner site. -/
def mid (j : CubicSite) := lateral j + 1

theorem innerSwap (j : CubicSite) : mirror (mid j) j = Matter.outward j := rfl

theorem outerSwap (j : CubicSite) : mirror (mid j) (Matter.outward j) = j :=
  twice (mid j) j

theorem pairMirror (j i : CubicSite) :
    mirror (mid j) i ∈ Release.pairSet j ↔ i ∈ Release.pairSet j := by
  have t (l : CubicSite) : mirror (mid j) i = l ↔ i = mirror (mid j) l := by
    constructor <;> intro h
    · rw [← h,twice]
    · rw [h,twice]
  simp only [Release.pairSet,Finset.mem_insert,Finset.mem_singleton,t,outerSwap,innerSwap,or_comm]

theorem expandMirror {b : ℤ} {A : Patch} (h : ∀ i ∈ A, mirror b i ∈ A) :
    ∀ i ∈ expand A, mirror b i ∈ expand A := by
  intro i l
  rcases Finset.mem_union.mp l with g|g
  · exact Finset.mem_union_left _ (h i g)
  obtain ⟨j,u,w⟩ := Finset.mem_biUnion.mp g
  obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp w
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨_,h j u,Finset.mem_image.mpr ⟨_,Finset.mem_univ (flipDir d),(mirroredNeighbor b j d).symm⟩⟩)

def cells (j : CubicSite) (k : ℕ) := reach (Release.pairSet j) (k+1)

theorem supportMirror (j : CubicSite) (k : ℕ) :
    Dynamic.reflected (mid j) (cells j k) = cells j k := by
  have h (m : ℕ) : ∀ i ∈ reach (Release.pairSet j) m,
      mirror (mid j) i ∈ reach (Release.pairSet j) m := by
    induction m with
    | zero => exact fun i a => (pairMirror j i).mpr a
    | succ m ih => exact expandMirror ih
  ext i
  have l : mirror (mid j) i ∈ cells j k ↔ i ∈ cells j k :=
    ⟨fun z => by simpa only [twice,cells] using h (k+1) _ z,h (k+1) _⟩
  simpa only [twice] using (flipMember (mid j) (cells j k) (mirror (mid j) i)).trans l

abbrev Field := CubicSite → C3

def reverse (j : CubicSite) (f : Field) := f ∘ mirror (mid j)

/-- The same bilinear expression gives both the current and its first
variation. Both orientations and all three area components are retained. -/
def pairing (D : Patch) (f g : Field) :=
  ∑ i ∈ D, ∑ d : C19Neighbor,
    (Release.axis (nb i d) - Release.axis i) * c19Weight d *
      (-(1/361:ℝ) * ∑ u : Fin 3, (star (f i u)*g (nb i d) u + star (g i u)*f (nb i d) u).im)

theorem driftSquare (D : Patch) (q : Q) :
    pairing D (W q) (W q) = 2 * Matter.drift D Release.axis q := by
  simp only [pairing,Matter.drift,flowArea,Complex.add_im]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro u _
  ring

theorem anti (j : CubicSite) (k : ℕ) (f g : Field) :
    pairing (cells j k) (reverse j f) (reverse j g) = -pairing (cells j k) f g := by
  have e (i l) : Release.axis (mirror (mid j) i) - Release.axis (mirror (mid j) l) =
      -(Release.axis i - Release.axis l) := by
    simp [Release.axis,lateral,mirror]
    ring
  conv_rhs => arg 1; arg 1; rw [← supportMirror j k]
  rw [pairing,pairing,Dynamic.reflected,Finset.sum_image
    (Function.Involutive.injective (twice _)).injOn,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_neg_distrib]
  apply Fintype.sum_equiv flipDir
  intro d
  simp only [reverse,Function.comp_apply,keepWeight,← mirroredNeighbor,e,neg_mul,neg_neg]

theorem symmetric (D : Patch) (f g : Field) : pairing D f g = pairing D g f := by
  unfold pairing
  congr 1
  funext i
  apply Finset.sum_congr rfl
  intro d _
  simp only [add_comm (star (f i _) * _)]

theorem splitLeft (D : Patch) (f g u : Field) :
    pairing D (f-g) u = pairing D f u - pairing D g u := by
  simp only [pairing,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro w _
  simp only [Pi.sub_apply,star_sub,sub_mul,mul_sub,Complex.sub_im,Complex.add_im]
  ring

theorem splitRight (D : Patch) (u f g : Field) :
    pairing D u (f-g) = pairing D u f - pairing D u g := by
  rw [symmetric,splitLeft,symmetric D f,symmetric D g]

variable (j : CubicSite) (a v : ℝ)

def field (k : ℕ) (s : ℝ) : Field := W (runBody j a v s (k+1))

def contrast (f : Field) : Field := f - reverse j f

theorem oddPart (k : ℕ) (f g : Field) :
    2 * pairing (cells j k) f g =
      pairing (cells j k) f (contrast j g) +
      pairing (cells j k) (contrast j f) (reverse j g) := by
  rw [contrast,contrast,splitRight,splitLeft,anti]
  ring

theorem restPrior :
    viewed (mid j) (priorPair (Release.pairSet j) (driveAt j 0) a 0) =
      priorPair (Release.pairSet j) (driveAt j 0) a 0 := by
  have g (n) := gravityMirror (b:=mid j) (s:=0) (Or.inr rfl) n
  have p (n i) : (history 0 n).psi (mirror (mid j) i) = (history 0 n).psi i :=
    congrFun (congrArg (fun x : Q => x.psi) (g n)) i
  have c (n i) : (history 0 n).chi (mirror (mid j) i) = (history 0 n).chi i :=
    congrFun (congrArg (fun x : Q => x.chi) (g n)) i
  simp only [priorPair,viewed,Function.comp_def,pairMirror,p,c,driveAt,ite_self,offsetP,
    supplement,dose,popZero,pitchZero,rad,radius,zero_mul,sub_zero]

theorem restMirror (n : ℕ) :
    viewed (mid j) (runBody j a 0 0 n) = runBody j a 0 0 n := by
  have h := (pairDressed (Release.pairSet j) (driveAt j 0) a environment.self_of_nhds.1).body
  change Stage1.FreelyEvolves Wave.tick (runBody j a 0 0) at h
  induction n using Nat.twoStepInduction with
  | zero => exact restPrior j a
  | one => exact gravityMirror (s:=0) (Or.inr rfl) 1
  | more n u w => rw [forced h n,← mirrorAdvance,u,w]

theorem evenRest (k : ℕ) : reverse j (field j a 0 k 0) = field j a 0 k 0 :=
  congrArg W (restMirror j a (k+1))

theorem restZero (k : ℕ) :
    Matter.drift (cells j k) Release.axis (runBody j a 0 0 (k+1)) = 0 := by
  have y := anti j k (field j a 0 k 0) (field j a 0 k 0)
  rw [evenRest,field,driftSquare] at y
  linarith

theorem fixedCenter {j : CubicSite} (hj : 0 < lateral j) (a : ℝ) (m N : ℕ) (hn : 0 < N) :
    Ranging.baseline (record hj a 0 m N hn) = (lateral j:ℝ)+1 := by
  induction m with
  | zero => exact PushBalance.radius hj a 0 N hn
  | succ m h =>
    have z : Mobility.value j 0 m (a,0) = 0 := by
      unfold Mobility.value
      rw [show reach (Release.pairSet j) (m+1) = cells j m from rfl,restZero]
      ring
    rw [Mobility.rangeStep,h,z,mul_zero,sub_zero]

/-- First variation of the exterior area. This includes the variations
of both χ and Ψ on the actual pushed history. -/
def variation (k : ℕ) : Field :=
  fun i u => deriv (fun s => field j a v k s i u) 0

theorem localVariation {f g : ℝ → ℂ} (h : DifferentiableAt ℝ f 0)
    (w : DifferentiableAt ℝ g 0) :
    HasDerivAt (fun s => (star (f s) * g s).im)
      (star (deriv f 0)*g 0 + star (f 0)*deriv g 0).im 0 := by
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (h.hasDerivAt.star.fun_mul w.hasDerivAt)

theorem driftSlope {j : CubicSite} (hj : 0 < lateral j) (a v : ℝ) (k : ℕ) :
    HasDerivAt (fun s => Matter.drift (cells j k) Release.axis (runBody j a v s (k+1)))
      (pairing (cells j k) (variation j a v k) (field j a v k 0)) 0 := by
  have h := areaSmooth (allRegular hj a v (k+1))
  simp only [Matter.drift,flowArea,pairing,variation,field]
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro d _
  apply HasDerivAt.const_mul
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro u _
  exact localVariation (h i u) (h (nb i d) u)

/-- The zero-source control is fixed before differentiating. -/
def chargeSum (s : ℝ) := (dose (Matter.outward j) s + dose j s)/(1/19)

theorem chargeSlope {j : CubicSite} (hj : 0 < lateral j) :
    DifferentiableAt ℝ (chargeSum j) 0 :=
  (Release.amountSmooth hj 0).congr_of_eventuallyEq (Release.amountLaw hj 0).symm

theorem positive {j : CubicSite} (hj : 0 < lateral j) : 0 < chargeSum j 0 := by
  obtain ⟨l,r,_⟩ := nearer hj
  exact div_pos (add_pos (positiveDose l).self_of_nhds (positiveDose r).self_of_nhds)
    (by norm_num)

def response (k : ℕ) :=
  let X := field j a v k 0
  let Z := variation j a v k
  let D := cells j k
  19 / (2 * chargeSum j 0) *
    (pairing D X (contrast j Z) +
     pairing D (contrast j X) (reverse j Z) -
     deriv (chargeSum j) 0 / chargeSum j 0 * pairing D X X)

theorem responseExact {j : CubicSite} (hj : 0 < lateral j) (a v : ℝ) (k : ℕ) :
    Passage.track hj a v k = response j a v k := by
  have q := (positive hj).ne'
  have t := ((driftSlope hj a v k).const_mul 19).fun_div (chargeSlope hj).hasDerivAt q
  rw [Mobility.trackEq]
  change deriv (fun s => 19 * Matter.drift (cells j k) Release.axis
    (runBody j a v s (k+1)) / chargeSum j s) 0 = _
  rw [t.deriv,response]
  rw [← oddPart,symmetric _ (variation j a v k),field,driftSquare]
  field_simp

def stationary (k : ℕ) :=
  19 / (2 * chargeSum j 0) *
    pairing (cells j k) (field j a 0 k 0) (contrast j (variation j a 0 k))

theorem releaseExact {j : CubicSite} (hj : 0 < lateral j) (a : ℝ) (k : ℕ) :
    Passage.track hj a 0 k = stationary j a k := by
  rw [responseExact hj,response,stationary]
  have z : pairing (cells j k) (field j a 0 k 0) (field j a 0 k 0) = 0 := by
    rw [field,driftSquare,restZero,mul_zero]
  have e : contrast j (field j a 0 k 0) = 0 := by rw [contrast,evenRest,sub_self]
  have u (g : Field) : pairing (cells j k) 0 g = 0 := by simp [pairing]
  rw [z,e,u,mul_zero,add_zero,sub_zero]

theorem recordSlope {j : CubicSite} (hj : 0 < lateral j) (a v : ℝ) (m N : ℕ) (hn : 0 < N) :
    bodyRate (record hj a v m N hn) =
      (response j a v (m+N) - response j a v m) / N := by
  rw [Passage.window,responseExact,responseExact]

theorem releaseSlope {j : CubicSite} (hj : 0 < lateral j) (a : ℝ) (m N : ℕ) (hn : 0 < N) :
    bodyRate (record hj a 0 m N hn) =
      (stationary j a (m+N) - stationary j a m) / N := by
  rw [Passage.window,releaseExact,releaseExact]

/-- The freely moving control, with the actual nonzero drive. The center
increment is a cross term between reflected sum and difference fields. -/
def total (j : CubicSite) (f : Field) := f + reverse j f

theorem splitPlus (D : Patch) (u f g : Field) :
    pairing D u (f+g) = pairing D u f + pairing D u g := by
  have e := splitRight D u (f+g) g
  rw [add_sub_cancel_right] at e
  linarith

theorem momentPair (k : ℕ) (f : Field) :
    pairing (cells j k) (contrast j f) (total j f) =
      2 * pairing (cells j k) f f := by
  rw [total,contrast,splitPlus,splitLeft,splitLeft,anti,
    symmetric _ (reverse j f) f]
  ring

def motion (k : ℕ) :=
  let X := field j a v k 0
  pairing (cells j k) (contrast j X) (total j X)

theorem motionLaw (k : ℕ) :
    motion j a v k = 4 * Matter.drift (cells j k) Release.axis (runBody j a v 0 (k+1)) := by
  unfold motion
  rw [momentPair,field,driftSquare]
  ring

theorem freeStep {j : CubicSite} (hj : 0 < lateral j) (a v : ℝ) (k N : ℕ) (hn : 0 < N) :
    Ranging.baseline (record hj a v k N hn) - Ranging.baseline (record hj a v (k+1) N hn) =
      motion j a v k / (76 * chargeSum j 0) := by
  rw [Mobility.rangeStep,motionLaw]
  rw [← div_div]
  unfold Mobility.value cells chargeSum
  ring

theorem freeWindow {j : CubicSite} (hj : 0 < lateral j) (a v : ℝ) (m N : ℕ) (hn : 0 < N) :
    (∑ l ∈ Finset.range N, motion j a v (m+l)) =
      76 * chargeSum j 0 * (Ranging.baseline (record hj a v m N hn) -
        Ranging.baseline (record hj a v (m+N) N hn)) := by
  let f (l) := Ranging.baseline (record hj a v (m+l) N hn)
  have eq (l) : motion j a v (m+l) = -(76*chargeSum j 0) * (f (l+1) - f l) := by
    have e := (eq_div_iff (mul_ne_zero (by norm_num) (positive hj).ne')).mp
      (freeStep hj a v (m+l) N hn)
    rw [← e]
    unfold f
    rw [Nat.add_assoc]
    ring
  simp only [eq,← Finset.mul_sum]
  rw [Finset.sum_range_sub f]
  simp only [f,Nat.add_zero]
  ring

def cost (D : Patch) (f : Field) :=
  ∑ i ∈ D, ∑ d : C19Neighbor,
    |(Release.axis (nb i d) - Release.axis i)*c19Weight d| *
      ∑ k : Fin 3, (Complex.normSq (f i k) + Complex.normSq (f (nb i d) k))

theorem productCost (x y : ℂ) {z : ℝ} (h : 0 ≤ z) :
    2*z*|(star x*y).im| ≤ z^2*Complex.normSq x + Complex.normSq y := by
  have a := Complex.abs_im_le_norm (star x*y)
  rw [norm_mul,norm_star] at a
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
  linarith only [mul_le_mul_of_nonneg_left a (show 0 ≤ 2*z by positivity),
    sq_nonneg (z*‖x‖-‖y‖)]

theorem bondCost (x y u v : ℂ) {z : ℝ} (h : 0 ≤ z) :
    2*z*|(star x*v + star u*y).im| ≤
      z^2*(Complex.normSq x + Complex.normSq y) + (Complex.normSq u + Complex.normSq v) := by
  have f := productCost y u h
  rw [show (star y*u).im = -(star u*y).im by
    simp [Complex.mul_im]; ring,abs_neg] at f
  rw [Complex.add_im]
  linarith only [f,productCost x v h,mul_le_mul_of_nonneg_left
    (abs_add_le (star x*v).im (star u*y).im) (show 0 ≤ 2*z by positivity)]

theorem price (D : Patch) (f g : Field) {z : ℝ} (h : 0 ≤ z) :
    722*z*|pairing D f g| ≤ z^2*cost D f + cost D g := by
  unfold pairing cost
  have l : 0 ≤ 722*z := by positivity
  apply le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) l)
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  apply le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) l)
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro d _
  rw [abs_mul,abs_mul (-(1/361:ℝ)),abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 1/361)]
  let b := |(Release.axis (nb i d) - Release.axis i)*c19Weight d|
  rw [mul_left_comm (722*z) b,mul_left_comm (z^2) b,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [← mul_assoc,show 722*z*(1/361) = 2*z by ring]
  apply le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity))
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => bondCost _ _ _ _ h

def asymmetric (k : ℕ) := cost (cells j k) (contrast j (field j a v k 0))
def common (k : ℕ) := cost (cells j k) (total j (field j a v k 0))

theorem windowCost (m N : ℕ) {z : ℝ} (h : 0 ≤ z) :
    722*z*|∑ l ∈ Finset.range N, motion j a v (m+l)| ≤
      z^2*(∑ l ∈ Finset.range N, asymmetric j a v (m+l)) +
        ∑ l ∈ Finset.range N, common j a v (m+l) := by
  apply le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity))
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun l _ => price _ _ _ h

theorem squarePrice {A C M : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ C)
    (h : ∀ z : ℝ, 0 ≤ z → 722*z*|M| ≤ z^2*A + C) :
    (361*M)^2 ≤ A*C := by
  rcases ha.eq_or_lt with l | l
  · by_cases m : M = 0
    · simp [← l,m]
    have u := h ((C+1)/(722*|M|)) (by positivity)
    rw [← l,mul_zero,zero_add] at u
    have b := abs_pos.mpr m
    field_simp at u
    linarith
  · have u := h (361*|M|/A) (by positivity)
    field_simp at u
    nlinarith only [u,sq_abs M]

theorem costPos (D : Patch) (f : Field) : 0 ≤ cost D f := by
  unfold cost
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ =>
      add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))

theorem displacementCost {j : CubicSite} (hj : 0 < lateral j) (a v : ℝ) (m N : ℕ) (hn : 0 < N) :
    (361 * (76 * chargeSum j 0 * (Ranging.baseline (record hj a v m N hn) -
      Ranging.baseline (record hj a v (m+N) N hn))))^2 ≤
      (∑ l ∈ Finset.range N, asymmetric j a v (m+l)) *
      ∑ l ∈ Finset.range N, common j a v (m+l) := by
  rw [← freeWindow]
  exact squarePrice (Finset.sum_nonneg fun _ _ => costPos _ _)
    (Finset.sum_nonneg fun _ _ => costPos _ _) (fun _ h => windowCost j a v m N h)

/-- A common complex phase of W is invisible. Its common amplitude gain
must be compared with the measured charge gain, including on a moving
control. Remove both before testing the sign. -/
def relative (k : ℕ) (phase : ℝ) : Field :=
  let g := deriv (chargeSum j) 0 / (2*chargeSum j 0)
  variation j a v k - fun i u =>
    ((g:ℂ) + (phase:ℂ)*Complex.I) * field j a v k 0 i u

theorem gauge (D : Patch) (f : Field) (z : ℂ) :
    pairing D f (fun i u => z*f i u) = z.re * pairing D f f := by
  simp only [pairing,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro k _
  simp [Complex.mul_re,Complex.mul_im]
  ring

theorem normalized (k : ℕ) (phase : ℝ) :
    response j a v k =
      19 / chargeSum j 0 * pairing (cells j k) (field j a v k 0) (relative j a v k phase) := by
  rw [response,relative,← oddPart,splitRight,gauge]
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,
    Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem responseBound (k : ℕ) (phase : ℝ) :
    (19 * chargeSum j 0 * response j a v k)^2 ≤
      cost (cells j k) (field j a v k 0) * cost (cells j k) (relative j a v k phase) := by
  rw [normalized j a v k phase]
  by_cases h : chargeSum j 0 = 0
  · rw [h,mul_zero,zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact mul_nonneg (costPos ..) (costPos ..)
  rw [← mul_assoc,show (19:ℝ) * chargeSum j 0 * (19/chargeSum j 0) = 361 by field_simp; norm_num]
  exact squarePrice (costPos ..) (costPos ..) (fun _ l => price _ _ _ l)

/-- A signed test for the measured comparison. The phase may be
chosen independently at both endpoints since it cancels identically. -/
def signal (k : ℕ) (phase : ℝ) :=
  pairing (cells j k) (field j a v k 0) (relative j a v k phase)

theorem comparison {j : CubicSite} (hj : 0 < lateral j) (a v : ℝ) (m N : ℕ) (hn : 0 < N)
    (p : Sample) {n : ℕ} (h : Ranging.Aligned p n) (same : p.p = record hj a v m N hn)
    (ω c u w : ℝ) :
    Release.conversion n * (optical p ω - c * material p) =
      (1 / Real.sqrt 2) * (Passage.beam p -
        (c/4) * (Ranging.baseline p.p)^2 * (Receiver.legTime 76 n / Ranging.rate)^2 *
        (19 / chargeSum j 0) * (signal j a v (m+N) u - signal j a v m w) / N) := by
  have t : Release.conversion n * material p =
      1 / Real.sqrt 2 * ((Ranging.baseline p.p)^2 *
        (Receiver.legTime 76 n / Ranging.rate)^2 / 4) * bodyRate p.p := by
    rw [material,Ranging.reducedMass p n h,← mul_assoc,← mul_assoc,units _ h]
  rw [mul_sub,opticalLaw _ h,mul_left_comm (Release.conversion n) c,t,same,recordSlope,
    normalized _ _ _ (m+N) u,normalized _ _ _ m w]
  unfold signal
  ring

/-- For the release the common part of the variation cancels exactly.
No smallness condition on the unperturbed amplitude is needed. -/
theorem releaseCost (k : ℕ) :
    (38 * chargeSum j 0 * stationary j a k)^2 ≤
      cost (cells j k) (field j a 0 k 0) *
        cost (cells j k) (contrast j (variation j a 0 k)) := by
  rw [stationary]
  by_cases h : chargeSum j 0 = 0
  · rw [h,mul_zero,zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact mul_nonneg (costPos ..) (costPos ..)
  rw [← mul_assoc,show (38:ℝ) * chargeSum j 0 * (19/(2*chargeSum j 0)) = 361 by
    field_simp; norm_num]
  exact squarePrice (costPos ..) (costPos ..) (fun _ l => price _ _ _ l)

end LightDeflection.PairReflection
