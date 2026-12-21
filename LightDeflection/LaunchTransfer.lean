import LeanMaxwellDerivation.Radiation
import LightDeflection.PulseArrival
import LightDeflection.GlobalCurrent
import LightDeflection.GlobalForward

noncomputable section
namespace LightDeflection.MaxwellReuse
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.PulseSpeed

/-- The Maxwell radiation and energy theorems apply to the incident mode itself.
The finite splice and the populated propagating pulse are distinct preparations. -/
theorem incident (a : Launch) : Wave.Radiation (mode a) := Wave.radiation (mode a)

/-- The forward branch selected for pulse timing has an initial response on the
actual two-site launch, with the exact finite-time correction.
This does not imply that the branch dominates or survives transmission. -/
theorem timedLaunch {y : ℝ} (h : High y) :
    0 < (deriv pitch y)⁻¹ ∧ seen 22 (-y) ∧
    (alpha * circle (-y)).re < (circle Modes.phase).re ∧
    (∀ d : ℤ, 1 ≤ d → d ≤ 2 → ∀ u : ℂ, u ≠ 0 → 0 < link (-y) d u) ∧
    ∃ U V : ℂ, U ≠ 0 ∧ V ≠ 0 ∧ ∀ j s,
      Modes.signal (-y) U V (trace j s) 0 ≠ 0 ∧
      ∀ N, demod (-y) U V (trace j s) N = Modes.signal (-y) U V (trace j s) 0 +
        ∑ n ∈ Finset.range N, drive 22 (-y) U V (trace j s) n := by
  have yp : 0 < y := by linarith [h.1,Real.pi_pos]
  have a := visibleNegative (L:=22) (by norm_num) (by norm_num) yp h.2.1 h.2.2.2.2
  have f := negativeBranch a (neg_lt_neg h.2.1) (neg_neg_of_pos yp)
  exact ⟨inv_pos.mpr (positiveDelay h),a,separated a,
    fun _ lo hi _ nz => (oriented (-y) lo hi nz).1.mpr f,launchedScore a⟩


abbrev pivot := Real.pi/3
abbrev vac := circle Modes.phase

theorem vacPhase : vac.re = 350/361 ∧ vac.im > 0 := by
  have e := Wave.phase_exact Modes.ray pivot
  change 2*(1-Real.cos Modes.phase) = dt^2 * symbol (Real.pi/3) at e
  rw [launchSymbol] at e
  unfold dt at e
  exact ⟨by change Real.cos Modes.phase = _; linarith,
    Real.sin_pos_of_pos_of_lt_pi phaseForward.1 phaseForward.2⟩

theorem phaseSum : 2 * ∑ d : C19Neighbor, (c19Weight d:ℂ)*(phaseRatio pivot d-1) = -22 := by
  have e := spatial pivot (0 : CubicSite)
  have z : profile pivot 0 = 1 := by
    apply Complex.ext <;> simp [profile,LeanDirac.latticePhase,Wave.carrier,Wave.profile,
      Wave.tangent,mode,exampleLaunch]
  change 2 * (∑ d : C19Neighbor, (c19Weight d:ℂ)*(profile pivot (nb 0 d)-profile pivot 0)) =
    -(symbol (Real.pi/3):ℂ)*profile pivot 0 at e
  simp only [profileRatio,z,mul_one,launchSymbol,Complex.ofReal_ofNat] at e
  exact e

theorem weightStep (i : CubicSite) (d : C19Neighbor) :
    phaseRatio pivot d * weight (nb i d) = weight i := by
  rw [phaseRatio,weight,weight,circleTimes]
  have p (l : CubicSite) :
      LeanDirac.latticePhase (Wave.scale pivot Modes.ray) l = (depth l:ℝ)*pivot := by
    simp [LeanDirac.latticePhase,Wave.scale,Modes.ray,LightDeflection.Dynamic.direction,
      Fin.sum_univ_three,depth]; ring
  change circle (_ + (Modes.phase - LeanDirac.latticePhase (Wave.scale pivot Modes.ray) _)) =
    circle (Modes.phase - LeanDirac.latticePhase (Wave.scale pivot Modes.ray) _)
  rw [p,p,stepDepth,rise]
  congr 1
  push_cast
  ring

def project (R : Patch) (f : CubicSite → ℂ) := ∑ i ∈ R, weight i * f i

theorem shifted {f : CubicSite → ℂ} {D R : Patch}
    (off : ∀ i, i ∉ D → f i = 0) (sub : expand D ⊆ R) (d : C19Neighbor) :
    project R (fun i => f (nb i d)) = phaseRatio pivot d * project R f := by
  have e : (∑ i ∈ R, weight (nb i d) * f (nb i d)) = project R f := by
    apply Complex.ext
    · simpa only [project,Complex.re_sum] using
        fullShift (fun k => (weight k * f k).re) D R (by intros; simp [off _ ‹_›]) sub d
    · simpa only [project,Complex.im_sum] using
        fullShift (fun k => (weight k * f k).im) D R (by intros; simp [off _ ‹_›]) sub d
  rw [← e,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc,weightStep]

theorem springSum {f : CubicSite → ℂ} {D R : Patch}
    (off : ∀ i, i ∉ D → f i = 0) (sub : expand D ⊆ R) :
    project R (fun i => 2*bonds i f) = -22*project R f := by
  have sum (d : C19Neighbor) : (∑ i ∈ R, weight i *
      ((c19Weight d:ℂ)*(f (nb i d)-f i))) =
      ((c19Weight d:ℂ)*(phaseRatio pivot d-1))*project R f := by
    have e := shifted off sub d
    unfold project at e ⊢
    simp_rw [mul_left_comm (weight _) (c19Weight d:ℂ),mul_sub (weight _)]
    rw [← Finset.mul_sum,Finset.sum_sub_distrib,e]
    ring
  change (∑ i ∈ R, weight i * (2*bonds i f)) = _
  simp_rw [mul_left_comm (weight _) 2]
  rw [← Finset.mul_sum]
  have p (i : CubicSite) : weight i * bonds i f =
      ∑ d : C19Neighbor, weight i * ((c19Weight d:ℂ)*(f (nb i d)-f i)) := Finset.mul_sum _ _ _
  simp_rw [p]
  rw [Finset.sum_comm]
  simp_rw [sum]
  rw [← Finset.sum_mul,← mul_assoc,phaseSum]

variable (j : CubicSite) (s : ℝ)

def raw (n : ℕ) := project (reach (tandem j) (n-1)) (launchField j s n)

theorem rawStep (n : ℕ) :
    raw j s (n+2) = (2-(dt:ℂ)^2*22)*raw j s (n+1)-raw j s n +
      (dt:ℂ)^2*project (cloud j n) (Carrier.forcing (lit (setup j) s (n+1))) := by
  have cut (k : ℕ) (h : k ≤ n+2) : raw j s k = project (cloud j n) (launchField j s k) := by
    apply Finset.sum_subset (reachMono _ (show k-1 ≤ n+1 by omega))
    intro i _ hi
    have a : launchField j s k i = 0 := by
      cases k with
      | zero => exact (Carrier.silent (setup j) s (N:=0) hi 0 le_rfl).1
      | succ k => exact (Carrier.silent (setup j) s (N:=k) hi k le_rfl).2
    rw [a,mul_zero]
  have spring := springSum (f:=launchField j s (n+1)) (D:=reach (tandem j) n) (R:=cloud j n)
    (fun i hi => (Carrier.silent (setup j) s hi n le_rfl).2) (Finset.Subset.refl _)
  rw [cut _ (by omega),cut _ (by omega),cut _ (by omega)]
  have step : project (cloud j n) (launchField j s (n+2)) =
      2*project (cloud j n) (launchField j s (n+1)) - project (cloud j n) (launchField j s n) +
      (dt:ℂ)^2*(project (cloud j n) (Carrier.forcing (lit (setup j) s (n+1))) +
        project (cloud j n) (fun i => 2*bonds i (launchField j s (n+1)))) := by
    simp only [project,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [nativeStep]
    simp only [Modes.increment,launchField,Carrier.amp,show Wave.tick = dt from rfl]
    ring
  rw [step,spring]
  ring

theorem firstTwo : raw j s 0 = vac*2 ∧ raw j s 1 = 2 := by
  obtain ⟨u,_,v,_⟩ := start j s
  have a : alpha ≠ 0 := right_ne_zero_of_mul_eq_one reference_rotors.1
  constructor
  · apply mul_left_cancel₀ a
    simpa [trace,raw,launchField,Carrier.amp,project] using u
  · have b : alpha*star alpha=1 := (mul_comm _ _).trans reference_rotors.1
    change alpha * star alpha^1 * raw j s 1 = 2 at v
    rwa [pow_one,b,one_mul] at v

theorem thirdLayer : (trace j s).u 2 = star alpha * (star vac*2) ∧ (trace j s).v 2 = 0 := by
  have phaseEq : 2-(dt:ℂ)^2*22 = vac + star vac := by
    apply Complex.ext <;> simp [dt,vacPhase.1] <;> norm_num
  obtain ⟨u,v⟩ := firstTwo j s
  have h : raw j s 2 = star vac*2 := by
    rw [rawStep j s 0,u,v,phaseEq]
    have z : project (cloud j 0) (Carrier.forcing (lit (setup j) s 1)) = 0 := by
      simp [project,firstForceZero]
    rw [z]; ring
  constructor
  · change alpha * star alpha^2 * raw j s 2 = _
    rw [h,pow_two,← mul_assoc alpha, mul_comm alpha (star alpha), reference_rotors.1,one_mul]
  · have g := initial exampleLaunch pivot (tandemTip j) s
    have z : W (lit (setup j) s 1) = 0 := g.flat
    have zero (n : ℕ) (hn : n=0 ∨ n=1) (i : CubicSite) : (lit (setup j) s n).psi i 0 = 0 := by
      rcases hn with rfl|rfl <;> by_cases hi : depth i ≤ depth j <;>
        simp [lit,setup,Flyby.pair,packet,cross,evolve,LightDeflection.Dynamic.join,source,prepared,hi,
          fun k => (gravityAxial s k i).2.2.1]
    have r (i : CubicSite) : (lit (setup j) s 2).psi i 0 = 0 := by
      have e : Stage1.FreelyEvolves Wave.tick (lit (setup j) s) := g.free
      rw [forced e 0]
      simp [advance,advanceRow,kickP,c3Add,c3ScaleReal,z,adj,LightDeflection.Dynamic.lap,
        scalarC19Laplacian,zero 0 (.inl rfl),zero 1 (.inr rfl)]
    simp [trace,r]

theorem unitParts {z : ℂ} (h : unit z) : z.re^2 + z.im^2 = 1 := by
  simpa [Complex.mul_re,pow_two] using congrArg Complex.re h

theorem alphaBounds : 0.92 < alpha.re ∧ alpha.re < 0.93 ∧ 0.36 < alpha.im ∧ alpha.im < 0.4 := by
  obtain ⟨u,_,_,i,_⟩ := reference_rotors
  have r : 0.92 < alpha.re ∧ alpha.re < 0.93 := by
    obtain ⟨_,_,_,_,l,h,_⟩ := reference_data
    unfold alpha LeanMetric.rotor dt
    simp only
    constructor <;> linarith
  exact ⟨r.1,r.2,by nlinarith [unitParts u],by nlinarith [unitParts u]⟩

theorem betaBounds : beta.re < 0.6 ∧ 0.8 < beta.im := by
  obtain ⟨_,u,_,_,r,i,_⟩ := reference_rotors
  have q : beta.re < 0.6 := by
    have g := reference_data.2.2.2.2.2.2.1
    unfold beta LeanMetric.rotor dt
    simp only
    linarith
  exact ⟨q,by nlinarith [unitParts u]⟩

theorem phaseBounds : 0.24 < vac.im ∧ vac.im < 0.25 := by
  have u : unit vac := unit_circle _
  obtain ⟨r,i⟩ := vacPhase
  constructor <;> nlinarith [unitParts u]

theorem highCos {y : ℝ} (h : High y) : Real.cos y < -0.28 := by
  have c := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ Real.pi/2) h.2.1.le h.1
  rw [Real.cos_pi_div_two] at c
  have s := Real.sin_pos_of_pos_of_lt_pi (by linarith [h.1,Real.pi_pos]) h.2.1
  have bh := h.2.2.2.1
  have t : 0 < t₀*PulseSpeed.B := mul_pos (by norm_num [t₀,dt]) coeff.2.1
  have b := t.trans bh
  simp only [PulseSpeed.b,LeanMetric.shift,Real.sin_neg,Real.cos_neg] at b
  have k : 0.8 * Real.sin y < 0.6 * (1-Real.cos y) := by
    linarith only [b,mul_lt_mul_of_pos_right betaBounds.2 s,
      mul_lt_mul_of_pos_right betaBounds.1 (show 0 < 1-Real.cos y by linarith)]
  have g := mul_pos (sub_pos.mpr k) (show 0 < 0.6*(1-Real.cos y)+0.8*Real.sin y by linarith)
  by_contra! a
  nlinarith only [g,Real.sin_sq_add_cos_sq y,
    mul_nonneg (show 0 ≤ Real.cos y+0.28 by linarith) (show 0 ≤ 1-Real.cos y by linarith)]

theorem turned {y : ℝ} (h : High y) : (alpha * circle (-y) * vac).re < 1/2 := by
  obtain ⟨ar,au,ai,ax⟩ := alphaBounds
  obtain ⟨q,l⟩ := vacPhase
  have p : 0.78 < (alpha*vac).re := by
    rw [Complex.mul_re,q]
    linarith only [ar,mul_lt_mul_of_pos_right ax l,phaseBounds.2]
  have r : (alpha*vac).im < 0.65 := by
    rw [Complex.mul_im,q]
    linarith only [mul_lt_mul_of_pos_right au l,phaseBounds.2,ax]
  rw [mul_right_comm,Complex.mul_re]
  change (alpha*vac).re * Real.cos (-y) - (alpha*vac).im * Real.sin (-y) < 1/2
  rw [Real.cos_neg,Real.sin_neg]
  have s := Real.sin_pos_of_pos_of_lt_pi (by linarith [h.1,Real.pi_pos]) h.2.1
  linarith only [mul_lt_mul_of_pos_left (highCos h) (show 0 < (alpha*vac).re by exact lt_trans (by norm_num : (0:ℝ)<0.78) p),p,
    mul_lt_mul_of_pos_right r s,Real.sin_le_one y]

def turn (x : ℝ) := star (alpha * circle x * vac)

theorem scoreStart (x : ℝ) (U V : ℂ) :
    Modes.signal x U V (trace j s) 0 = U * 2 * (alpha*circle x - vac) := by
  obtain ⟨a,b,c,d⟩ := start j s
  unfold Modes.signal
  rw [a,b,c,d]
  exact (pure_scores alpha beta _ U V vac 0 2 0 reference_rotors.1 reference_rotors.2.1).1

theorem scoreTurn (x : ℝ) (U V : ℂ) :
    demod x U V (trace j s) 1 = turn x * Modes.signal x U V (trace j s) 0 := by
  obtain ⟨_,_,c,d⟩ := start j s
  obtain ⟨u,v⟩ := thirdLayer j s
  rw [scoreStart,demod,Modes.signal,score,c,d,u,v,turn,star_mul,star_mul,pow_one]
  have e : star vac * vac = 1 := unit_circle _
  linear_combination 2 * U * star (circle x) * star alpha * e

theorem turnNorm (x : ℝ) : ‖turn x‖ = 1 := by
  have a := norm_unit reference_rotors.1
  rw [Complex.normSq_eq_norm_sq] at a
  have b : ‖alpha‖ = 1 := by nlinarith [norm_nonneg alpha]
  rw [turn,norm_star,norm_mul,norm_mul,b,circleNorm,one_mul,circleNorm,one_mul]

theorem largeRotation {y : ℝ} (h : High y) : 1 < ‖turn (-y) - 1‖ := by
  have a : (turn (-y)).re < 1/2 := turned h
  have b : Complex.normSq (turn (-y)) = 1 := by rw [Complex.normSq_eq_norm_sq,turnNorm,one_pow]
  have e : 1 < Complex.normSq (turn (-y)-1) := by
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im] at b ⊢
    linarith
  rw [Complex.normSq_eq_norm_sq] at e
  nlinarith [norm_nonneg (turn (-y)-1)]

end LightDeflection.MaxwellReuse
