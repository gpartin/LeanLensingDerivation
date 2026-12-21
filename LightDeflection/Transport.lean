import LightDeflection.PushBalance
import LightDeflection.Calibration
import LightDeflection.EntranceRead
import LightDeflection.LinkSquares
import LightDeflection.CrestStorage
noncomputable section
namespace LightDeflection.Transport
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.Joint
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1500000


/-- One pair of time layers, two endpoints. The flux factorizes into
a temporal sum and a spatial sum even in the nonlinear regime. -/
theorem diagonalFactor (u v a b : ℂ) :
    4 * Modes.imbalance u v a b = dotR ((v-u)+(b-a)) ((b-v)+(a-u)) := by
  simp [Modes.imbalance,dotR,Complex.normSq_apply,Complex.mul_re]
  ring

def motion (u v a b : ℂ) := Complex.normSq (v-u) + Complex.normSq (b-a)
def jump (u v a b : ℂ) := Complex.normSq (b-v) + Complex.normSq (a-u)

theorem linkPrice (u v a b : ℂ) {z : ℝ} (hz : 0 ≤ z) :
    4*z*|Modes.imbalance u v a b| ≤ z^2 * motion u v a b + jump u v a b := by
  have e := pairCostBound ((z:ℂ) * ((v-u)+(b-a))) ((b-v)+(a-u))
  have f : dotR ((z:ℂ) * ((v-u)+(b-a))) ((b-v)+(a-u)) =
      z * (4 * Modes.imbalance u v a b) := by
    rw [diagonalFactor,dotR,dotR,mul_assoc,Complex.re_ofReal_mul]
  rw [f,abs_mul,abs_of_nonneg hz,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)] at e
  have time := mul_nonneg (sq_nonneg z) (Complex.normSq_nonneg ((v-u)-(b-a)))
  have space := Complex.normSq_nonneg ((b-v)-(a-u))
  simp only [motion,jump,pairCost,map_mul,Complex.ofReal_re,Complex.ofReal_im,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im] at e time space ⊢
  linarith only [e,time,space]

/-- Sum over all active directed crossing links and all updates, with
the same weights and support as the detector. -/
abbrev Row := CubicSite → C19Neighbor → ℕ → ℝ

def sumAt (r : Run) (N : ℕ) (t : ℤ) (f : Row) :=
  ∑ i ∈ reach r.A (N+1), ∑ d : C19Neighbor,
    if t ≤ depth i ∧ depth (nb i d) < t then
      c19Weight d * ∑ k ∈ Finset.range N, f i d k
    else 0

theorem weightPos (d : C19Neighbor) : 0 ≤ c19Weight d := by
  unfold c19Weight
  split <;> norm_num

variable (r : Run) (N : ℕ) (t : ℤ)

theorem sumPos (f : Row) (h : ∀ i d k, 0 ≤ f i d k) : 0 ≤ sumAt r N t f := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro d _
  split
  · exact mul_nonneg (weightPos d) (Finset.sum_nonneg fun k _ => h i d k)
  · exact le_rfl

theorem liftPrice (f u v : Row) (x y : ℝ)
    (h : ∀ i d k, x * f i d k ≤ y * u i d k + v i d k) :
    x * sumAt r N t f ≤ y * sumAt r N t u + sumAt r N t v := by
  unfold sumAt
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro d _
  split
  · rw [mul_left_comm x,mul_left_comm y,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (weightPos d)
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ => h i d k
  · simp

def both (f : ℂ → ℂ → ℂ → ℂ → ℝ) (q : History) : Row := fun i d k =>
  let u := fun m => Carrier.amp q m i
  let a := fun m => Carrier.amp q m (nb i d)
  f (u k) (u (k+1)) (a k) (a (k+1)) +
    f (u (k+1)) (u (k+2)) (a (k+1)) (a (k+2))

theorem powerExact (s : ℝ) :
    Carrier.net r s N t mass = sumAt r N t (both Modes.imbalance (lit r s)) := by
  simp only [Carrier.net,Flyby.plane,Flyby.mass,one_mul,sumAt,Carrier.across,Carrier.flow,
    squareCurrent,both,Finset.mul_sum]

theorem netPrice (s : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    4*z*|Carrier.net r s N t mass| ≤ z^2 * sumAt r N t (both motion (lit r s)) +
      sumAt r N t (both jump (lit r s)) := by
  have p (sign : ℝ) (b : ∀ x : ℝ, sign*x ≤ |x|) :
      (4*z*sign) * sumAt r N t (both Modes.imbalance (lit r s)) ≤
      z^2 * sumAt r N t (both motion (lit r s)) + sumAt r N t (both jump (lit r s)) := by
    have f (u v a c : ℂ) : 4*z*sign * Modes.imbalance u v a c ≤
        z^2 * motion u v a c + jump u v a c := by
      rw [mul_assoc (4*z)]
      exact (mul_le_mul_of_nonneg_left (b _) (by positivity)).trans (linkPrice _ _ _ _ hz)
    apply liftPrice
    intro i d k
    simp only [both,mul_add]
    rw [add_add_add_comm (z^2 * _) (z^2 * _)]
    exact add_le_add (f ..) (f ..)
  rw [powerExact]
  rcases le_total 0 (sumAt r N t (both Modes.imbalance (lit r s))) with h|h
  · rw [abs_of_nonneg h]
    simpa using p 1 (by intro x; simpa using le_abs_self x)
  · rw [abs_of_nonpos h]
    simpa [mul_neg] using p (-1) (by intro x; simpa using neg_le_abs x)

/-- Nonzero forward transport sets a floor on the spatial difference cost,
even if components interfere and some light crosses backwards. -/
theorem floorJump (s : ℝ) {P B : ℝ} (hp : 0 < P) (hb : 0 < B)
    (forward : P ≤ Carrier.net r s N t mass)
    (kin : sumAt r N t (both motion (lit r s)) ≤ B) :
    4 * P^2 ≤ B * sumAt r N t (both jump (lit r s)) := by
  have a := netPrice r N t s (show 0 ≤ 2*P/B by positivity)
  have u := mul_le_mul_of_nonneg_left (forward.trans (le_abs_self _))
    (show 0 ≤ 4*(2*P/B) by positivity)
  have v := mul_le_mul_of_nonneg_left kin (sq_nonneg (2*P/B))
  have y := u.trans (a.trans (add_le_add_left v _))
  field_simp at y
  linarith

/-- The reference restoring coefficient is fixed by the occupied point
history. Keep the entire deviation and the actual neighboring forces. -/
def drive (x : Q) (i : CubicSite) :=
  onC x i 0 + (Stage2.K:ℂ) * x.chi i 0 + 2 * bonds i (fun j => pullC x i j 0)

theorem restoring : 0 < Stage2.K := by
  norm_num [Stage2.K,bath,w,Stage2.slope]

theorem identity {q : History} (h : Stage1.FreelyEvolves Wave.tick q) (k : ℕ) (i : CubicSite) :
    (Stage2.K:ℂ) * Carrier.amp q (k+1) i =
      361 * (Carrier.amp q (k+1) i - Carrier.amp q k i) +
      361 * (Carrier.amp q (k+1) i - Carrier.amp q (k+2) i) + drive (q (k+1)) i := by
  unfold Carrier.amp drive
  rw [forced h k]
  simp only [advance,advanceRow,Wave.tick,ApprovedLight.step,(Dynamic.decompose _ i 0).1]
  push_cast
  ring

theorem exposurePrice {q : History} (h : Stage1.FreelyEvolves Wave.tick q)
    (k : ℕ) (i : CubicSite) :
    Stage2.K^2 * Complex.normSq (Carrier.amp q (k+1) i) ≤
      9 * 361^2 / 4 * (Complex.normSq (Carrier.amp q (k+1) i - Carrier.amp q k i) +
        Complex.normSq (Carrier.amp q (k+2) i - Carrier.amp q (k+1) i)) +
      9 * Complex.normSq (drive (q (k+1)) i) := by
  have z := threeSquares (361 * (Carrier.amp q (k+1) i - Carrier.amp q k i))
    (361 * (Carrier.amp q (k+1) i - Carrier.amp q (k+2) i)) (drive (q (k+1)) i)
  rw [← identity h k i,show Carrier.amp q (k+1) i - Carrier.amp q (k+2) i =
    -(Carrier.amp q (k+2) i - Carrier.amp q (k+1) i) by abel] at z
  norm_num [map_mul,Complex.normSq_ofReal,sq] at z
  rw [← Complex.normSq_neg (Carrier.amp q (k+1) i - Carrier.amp q (k+2) i),neg_sub] at z
  linarith only [z]

def middle (q : History) : Row := fun i d k =>
  Complex.normSq (Carrier.amp q (k+1) i) + Complex.normSq (Carrier.amp q (k+1) (nb i d))

def remainder (q : History) : Row := fun i d k =>
  9 * Complex.normSq (drive (q (k+1)) i) + 9 * Complex.normSq (drive (q (k+1)) (nb i d))

theorem fieldBound (s : ℝ) :
    Stage2.K^2 * sumAt r N t (middle (lit r s)) ≤
      9 * 361^2 / 4 * sumAt r N t (both motion (lit r s)) + sumAt r N t (remainder (lit r s)) := by
  have h : Stage1.FreelyEvolves Wave.tick (lit r s) := launched _ _ _ _ _
  apply liftPrice
  intro i d k
  simp only [middle,both,motion,remainder]
  linarith only [exposurePrice h k i,exposurePrice h k (nb i d)]

/-- Direct obstruction for the actual forward normalization. All sums
use the same crossing window and no projection onto a harmonic mode. -/
def driveCost (s : ℝ) :=
  9 * 361^2 / 4 * sumAt r N t (both motion (lit r s)) + sumAt r N t (remainder (lit r s))

theorem necessary (s : ℝ) {P B L δ : ℝ}
    (hp : 0 < P) (hb : 0 < B) (hd : 0 ≤ δ)
    (forward : P ≤ Carrier.net r s N t mass)
    (temporal : sumAt r N t (both motion (lit r s)) ≤ B)
    (cost : driveCost r N t s ≤ L)
    (regular : sumAt r N t (both jump (lit r s)) ≤ δ * sumAt r N t (middle (lit r s))) :
    4 * Stage2.K^2 * P^2 ≤ B * δ * L := by
  have m := floorJump r N t s hp hb forward temporal
  have u := (fieldBound r N t s).trans cost
  calc
    _ = Stage2.K^2 * (4 * P^2) := by ring
    _ ≤ Stage2.K^2 * (B * (δ * sumAt r N t (middle (lit r s)))) :=
      mul_le_mul_of_nonneg_left (m.trans (mul_le_mul_of_nonneg_left regular hb.le)) (sq_nonneg _)
    _ = B * δ * (Stage2.K^2 * sumAt r N t (middle (lit r s))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left u (mul_nonneg hb.le hd)

theorem requiredLoad (s : ℝ) {B L δ : ℝ}
    (hb : 0 < B) (hd : 0 ≤ δ)
    (pos : 0 < Carrier.net r s N t mass)
    (temporal : sumAt r N t (both motion (lit r s)) ≤ B * Carrier.net r s N t mass)
    (cost : driveCost r N t s ≤ L * Carrier.net r s N t mass)
    (regular : sumAt r N t (both jump (lit r s)) ≤ δ * sumAt r N t (middle (lit r s))) :
    4 * Stage2.K^2 ≤ B * δ * L := by
  have h := necessary r N t s pos (mul_pos hb pos) hd le_rfl temporal cost regular
  apply le_of_mul_le_mul_right _ (pow_pos pos 2)
  linarith only [h]

/-- On any of the four detector planes the relative spatial jump cannot
vanish if a finite uniform budget per net crossing is available. -/
theorem noSmoothPassage (x : ℕ → Joint.Shot) (z : ℕ → ℤ) (δ : ℕ → ℝ)
    (small : Tendsto δ atTop (𝓝 0)) {B L : ℝ} (hb : 0 < B)
    (control : ∀ᶠ n in atTop,
      let r := (x n).j
      let m := (x n).N
      let p := Carrier.net r 0 m (z n) mass
      0 < p ∧ 0 ≤ δ n ∧
      sumAt r m (z n) (both motion (lit r 0)) ≤ B * p ∧
      driveCost r m (z n) 0 ≤ L * p) :
    ¬ (∀ᶠ n in atTop,
      sumAt (x n).j (x n).N (z n) (both jump (lit (x n).j 0)) ≤
        δ n * sumAt (x n).j (x n).N (z n) (middle (lit (x n).j 0))) := by
  intro h
  have f := (small.const_mul B).mul_const L
  have k : 4 * Stage2.K^2 ≤ B * 0 * L := by
    apply ge_of_tendsto f
    filter_upwards [control,h] with n e g
    exact requiredLoad _ _ _ 0 hb e.2.1 e.1 e.2.2.1 e.2.2.2 g
  have y := restoring
  nlinarith

/-- Three time samples of the single measured transverse component.
The other five components need not agree with the Maxwell preparation. -/
def copies (q : History) (k : ℕ) (i : CubicSite) (a : Launch) (e : ℝ) :=
  ∀ m ≤ 2, Carrier.amp q (k+m) i = Carrier.amp (beam a e) (k+m) i

def stiffness (x : Q) (i : CubicSite) :=
  density (x.psi i) + 3*(density (x.chi i)-361)^5/19^8

theorem incident (a : Launch) (e : ℝ) (k : ℕ) (i : CubicSite) :
    361 * (Carrier.amp (beam a e) (k+1) i - Carrier.amp (beam a e) k i) +
    361 * (Carrier.amp (beam a e) (k+1) i - Carrier.amp (beam a e) (k+2) i) =
    (Modes.symbol e:ℂ) * Carrier.amp (beam a e) (k+1) i := by
  have d := Wave.recurrence (mode a) e k i 0
  have l := Wave.spatial_balance (mode a) (Wave.scale e Dynamic.direction)
    (((k+1:ℕ):ℝ) * Wave.phaseStep Dynamic.direction e) i 0
  rw [show (mode a).bias 0 = 0 from rfl,Complex.ofReal_zero,sub_zero] at l
  change 2 * scalarC19Laplacian infiniteGeometry
    (fun j => Carrier.amp (beam a e) (k+1) j) i =
    (Modes.symbol e:ℂ) * Carrier.amp (beam a e) (k+1) i at l
  change Carrier.amp (beam a e) (k+2) i - 2 * Carrier.amp (beam a e) (k+1) i +
      Carrier.amp (beam a e) k i = ((-(2*Wave.tick^2):ℝ):ℂ) *
      scalarC19Laplacian infiniteGeometry (fun j => Carrier.amp (beam a e) (k+1) j) i at d
  rw [← l]
  simp only [Wave.tick,ApprovedLight.step] at d
  push_cast at d
  linear_combination -361*d

variable {q : History} {a : Launch} {e : ℝ} {k : ℕ} {i : CubicSite}

theorem copyDrive (h : Stage1.FreelyEvolves Wave.tick q) (same : copies q k i a e) :
    drive (q (k+1)) i = ((Stage2.K - Modes.symbol e : ℝ):ℂ) * Carrier.amp q (k+1) i := by
  have u := identity h k i
  rw [same 1 (by decide),same 2 (by decide),show Carrier.amp q k i =
    Carrier.amp (beam a e) k i from same 0 (by decide),incident] at u
  rw [same 1 (by decide),Complex.ofReal_sub]
  linear_combination -u

theorem copyBonds (h : Stage1.FreelyEvolves Wave.tick q) (same : copies q k i a e) :
    2 * bonds i (fun j => pullC (q (k+1)) i j 0) =
      ((stiffness (q (k+1)) i - Modes.symbol e : ℝ):ℂ) * Carrier.amp q (k+1) i := by
  have u := copyDrive h same
  simp only [drive,onC,Carrier.amp,Complex.ofReal_sub,Complex.ofReal_neg] at u
  rw [Complex.ofReal_sub,stiffness,Carrier.amp]
  linear_combination u

theorem patchCopies (s : ℝ) (k : ℕ) (A : Patch)
    (cover : reach A (k+1) ⊆ r.A) (left : ∀ j ∈ reach A (k+1), depth j ≤ r.c) (hi : i ∈ A) :
    copies (lit r s) k i r.a r.e := by
  have u := EntranceTiming.patchMatch r.a r.e r.A r.c s (k+1) A cover left i hi
  have sub := reachMono A (Nat.le_succ k)
  have v := EntranceTiming.patchMatch r.a r.e r.A r.c s k A (sub.trans cover)
    (fun j h => left _ (sub h)) i hi
  intro m hm
  interval_cases m
  · exact congrFun v.1.2 0
  · exact congrFun u.1.2 0
  · exact congrFun u.2.2 0

theorem clockGap : ∀ᶠ e : ℝ in 𝓝 0, Modes.symbol e < Stage2.K / 4 := by
  have c : Continuous Modes.symbol := by simp_rw [funext diagonal]; fun_prop
  exact c.continuousAt.eventually (gt_mem_nhds (by
    rw [diagonal]
    simpa using (show 0 < Stage2.K / 4 from by have := restoring; positivity)))

theorem incidentLoad (h : Stage1.FreelyEvolves Wave.tick q) (same : copies q k i a e)
    (low : Modes.symbol e < Stage2.K / 4) :
    3 * Stage2.K / 4 * ‖Carrier.amp q (k+1) i‖ ≤ ‖drive (q (k+1)) i‖ := by
  rw [copyDrive h same,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((show 3 * Stage2.K / 4 ≤ Stage2.K - Modes.symbol e by
    linarith).trans (le_abs_self _)) (norm_nonneg _)

theorem requiredBonds (h : Stage1.FreelyEvolves Wave.tick q) (same : copies q k i a e)
    (low : Modes.symbol e < Stage2.K / 4) (occupied : Stage2.K / 2 ≤ stiffness (q (k+1)) i) :
    Stage2.K / 4 * ‖Carrier.amp q (k+1) i‖ ≤
      ‖2 * bonds i (fun j => pullC (q (k+1)) i j 0)‖ := by
  rw [copyBonds h same,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right
    ((show Stage2.K / 4 ≤ stiffness (q (k+1)) i - Modes.symbol e by linarith).trans
      (le_abs_self _)) (norm_nonneg _)

theorem constantModulus (a : Launch) (e : ℝ) (k : ℕ) (i : CubicSite) :
    Complex.normSq (Carrier.amp (beam a e) k i) = a.amp^2 := by
  change Complex.normSq (Wave.carrier (mode a) (waveAngle e k i) 0) = _
  simp [Complex.normSq_apply,Wave.carrier,Wave.profile,Wave.tangent,mode]
  linear_combination a.amp^2 * Real.sin_sq_add_cos_sq (waveAngle e k i)

theorem cleanFlux (a : Launch) (e : ℝ) (k : ℕ) (i : CubicSite) (d : C19Neighbor) :
    Carrier.flow (beam a e) k i d =
      c19Weight d * (2*a.amp^2*Real.sin (Wave.phaseStep Dynamic.direction e)) *
        Real.sin (e*forward d) := by
  rw [← planeCurrent,Carrier.flow,Carrier.flux]
  simp only [constantModulus,sub_self,zero_sub,neg_add_cancel,div_eq_mul_inv]
  have w (j) : W (beam a e (k+1)) j = 0 := by
    funext u
    fin_cases u <;> simp [W,wedge,beam,Wave.history,c3Zero]
  simp only [Dynamic.current,feed,pullC,pullP]
  rw [w (nb i d),w i]
  simp [adj,dc,Carrier.amp,dotR]
  ring

theorem traceFlux {d : C19Neighbor} (x : copies q k i a e)
    (y : copies q k (nb i d) a e) :
    Carrier.flow q k i d = Carrier.flow (beam a e) k i d := by
  simp only [Carrier.flow,x 1 (by decide),x 2 le_rfl,y 1 (by decide),y 2 le_rfl,
    show Carrier.amp q k i = _ from x 0 (by decide),
    show Carrier.amp q k (nb i d) = _ from y 0 (by decide)]
  rfl

/-- The incoming wave itself does not have bounded deviation from the
populated oscillator per unit transported flux, even locally. -/
theorem incidentTest (a : Launch) (d : C19Neighbor) (L : ℝ) :
    ∀ᶠ e in 𝓝 (0:ℝ), ∀ (q : History) (k : ℕ) (i : CubicSite),
      Stage1.FreelyEvolves Wave.tick q → copies q k i a e →
      copies q k (nb i d) a e →
      L * |Carrier.flow q k i d| < Complex.normSq (drive (q (k+1)) i) := by
  let f : ℝ → ℝ := fun e => c19Weight d * (2*a.amp^2*Real.sin
    (Wave.phaseStep Dynamic.direction e)) * Real.sin (e*forward d)
  have c : ContinuousAt f 0 := by
    have t := (Wave.phase_derivative Dynamic.direction).continuousAt
    unfold f
    fun_prop
  have p : 0 < (3 * Stage2.K / 4)^2 * a.amp^2 := by
    have := restoring
    have := a.lit
    positivity
  have m := (c.abs.const_mul L).eventually
    (gt_mem_nhds (show L * |f 0| < (3 * Stage2.K / 4)^2 * a.amp^2 by simpa [f] using p))
  filter_upwards [clockGap,m] with e l z
  intro q k i h u v
  rw [traceFlux u v,cleanFlux]
  apply lt_of_lt_of_le z
  rw [← constantModulus a e (k+1) i,← u 1 (by decide),Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,← mul_pow]
  exact pow_le_pow_left₀ (by have := restoring; positivity) (incidentLoad h u l) _

end LightDeflection.Transport
