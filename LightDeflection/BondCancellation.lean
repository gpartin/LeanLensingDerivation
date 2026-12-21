import LightDeflection.MatchedResponse
noncomputable section
namespace LightDeflection.BondCancellation
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.Joint
open LightDeflection.OpticalReflection (wave drive screen)
open LightDeflection.PulseFlyby (route project energy moment)
set_option maxHeartbeats 1100000
/-- Restore only differences of this real coefficient across a bond. -/
def well (q : Q) (i : CubicSite) :=
  density (q.psi i) + 3*(density (q.chi i)-361)^5/19^8

/-- Neighbor spring and the entire area force, including backreaction. -/
def spatial (q : Q) (i : CubicSite) :=
  ((2/361:ℝ):ℂ) * adj (q.psi i) (lap (W q) i) 0 +
    2 * ∑ d : C19Neighbor, (c19Weight d:ℂ)*q.chi (nb i d) 0

def selfWeight : ℝ := 2 * ∑ d : C19Neighbor, c19Weight d

theorem splitKick (q : Q) (i : CubicSite) :
    Carrier.forcing q i + 2*bonds i (fun j => q.chi j 0) =
      spatial q i - ((well q i + selfWeight : ℝ):ℂ) * q.chi i 0 := by
  simp only [Carrier.forcing,onC,spatial,well,selfWeight,bonds,mul_sub,Finset.sum_sub_distrib,
    ← Finset.sum_mul,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_neg,
    Complex.ofReal_sum,Complex.ofReal_ofNat]
  ring

def contrast (q : Q) (i j : CubicSite) :=
  Wave.tick^2 * ((well q j - well q i) * dotR (q.chi i 0) (q.chi j 0)
    + dotR (spatial q i) (q.chi j 0) - dotR (q.chi i 0) (spatial q j))

/-- The common real spring coefficient cancels pointwise at every strength. -/
theorem cancel (r : Run) (s : ℝ) (n : ℕ) (i j : CubicSite) :
    dotR (drive r s n i) (wave r s (n+1) j) -
      dotR (wave r s (n+1) i) (drive r s n j) =
        contrast (lit r s (n+1)) i j := by
  simp only [OpticalReflection.drive,splitKick,wave,Carrier.amp,contrast]
  generalize lit r s (n+1) = q
  simp [dotR,Complex.mul_re,Complex.mul_im,pow_two]
  ring

def skew (f : Modes.Field) (n : ℕ) (i j : CubicSite) :=
  dotR (f (n+1) i) (f n j) - dotR (f n i) (f (n+1) j)

theorem step (r : Run) (s : ℝ) (n : ℕ) (i j : CubicSite) :
    skew (wave r s) (n+1) i j = skew (wave r s) n i j +
      contrast (lit r s (n+1)) i j := by
  rw [← cancel]
  unfold skew
  rw [OpticalReflection.evolveStep,OpticalReflection.evolveStep r s j n]
  simp [dotR,Complex.mul_re,Complex.mul_im]
  ring

def storage (f : Modes.Field) (n : ℕ) (i j : CubicSite) :=
  (Complex.normSq (f n j) - Complex.normSq (f n i) +
    (Complex.normSq (f (n+1) j) - Complex.normSq (f (n+1) i))) / 4

theorem one (f : Modes.Field) (n : ℕ) (i j : CubicSite) :
    Carrier.flux (f n i) (f (n+1) i) (f (n+2) i)
      (f n j) (f (n+1) j) (f (n+2) j) =
      storage f (n+1) i j - storage f n i j +
        (skew f n i j + skew f (n+1) i j)/2 := by
  rw [Modes.squareCurrent]
  simp [Modes.imbalance,storage,skew,dotR,Complex.normSq_apply,Complex.mul_re]
  ring

def historySum (r : Run) (s : ℝ) (N : ℕ) (i j : CubicSite) :=
  ∑ k ∈ Finset.range N, ((N:ℝ) - k - 1/2) * contrast (lit r s (k+1)) i j

theorem prefixLaw (r : Run) (s : ℝ) (N : ℕ) (i j : CubicSite) :
    (∑ k ∈ Finset.range N, contrast (lit r s (k+1)) i j) =
      skew (wave r s) N i j - skew (wave r s) 0 i j := by
  simpa only [step,add_sub_cancel_left] using
    Finset.sum_range_sub (fun k => skew (wave r s) k i j) N

theorem advanceSum (r : Run) (s : ℝ) (N : ℕ) (i j : CubicSite) :
    historySum r s (N+1) i j = historySum r s N i j +
      (skew (wave r s) N i j + skew (wave r s) (N+1) i j)/2 - skew (wave r s) 0 i j := by
  have e (k : ℕ) : (((N+1:ℕ):ℝ) - k - 1/2) * contrast (lit r s (k+1)) i j =
      ((N:ℝ) - k - 1/2) * contrast (lit r s (k+1)) i j + contrast (lit r s (k+1)) i j := by
    push_cast
    ring
  unfold historySum
  rw [Finset.sum_range_succ]
  simp_rw [e]
  rw [Finset.sum_add_distrib,prefixLaw,step]
  ring

def tail (r : Run) (s : ℝ) (N : ℕ) (i j : CubicSite) :=
  storage (wave r s) N i j + historySum r s N i j

/-- Summation at arbitrary source strength. The two initial layers
are independent of the source, even when the initial flux is nonzero. -/
theorem record (r : Run) (s : ℝ) (N : ℕ) (i : CubicSite) (d : C19Neighbor) :
    Modes.accumulated (wave r s) N i d =
      c19Weight d * (tail r s N i (nb i d) - storage (wave r 0) 0 i (nb i d) +
        (N:ℝ) * skew (wave r 0) 0 i (nb i d)) := by
  have h : skew (wave r s) 0 i (nb i d) = skew (wave r 0) 0 i (nb i d) := by
    unfold skew
    rw [OpticalReflection.fixedStart r s 0 (.inl rfl),
      OpticalReflection.fixedStart r s 1 (.inr rfl)]
  induction N with
  | zero =>
    simp [Modes.accumulated,tail,historySum,storage,
      OpticalReflection.fixedStart r s 0 (.inl rfl),OpticalReflection.fixedStart r s 1 (.inr rfl)]
  | succ N ih =>
    unfold Modes.accumulated at ih ⊢
    rw [Finset.sum_range_succ,ih,one]
    unfold tail
    rw [advanceSum,h,Nat.cast_succ]
    ring

/-- Subtract the same launch before taking the source derivative. -/
def residual (x : Shot) (s : ℝ) : Flyby.Bond := fun i d =>
  c19Weight d * (tail x.j s x.N i (nb i d) - tail x.j 0 x.N i (nb i d))

def signal (x : Shot) (t : ℤ) (s : ℝ) :=
  Flyby.plane (screen x) t (Flyby.offset x.b) (residual x s)

theorem planeLaw (x : Shot) (t : ℤ) (s : ℝ) :
    signal x t s = Carrier.net x.j s x.N t (Flyby.offset x.b) -
      Carrier.net x.j 0 x.N t (Flyby.offset x.b) := by
  have h (i d) : residual x s i d = Carrier.across x.j s x.N i d -
      Carrier.across x.j 0 x.N i d := by
    change _ = Modes.accumulated (wave x.j s) x.N i d -
      Modes.accumulated (wave x.j 0) x.N i d
    rw [record,record,residual]
    ring
  simp only [signal,Carrier.net,OpticalReflection.screen,Flyby.plane,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun d _ => ?_
  rw [h]
  split <;> ring

theorem receiver (p : Sample) (t : ℤ) :
    HasDerivAt (signal p.x t) (PulseFlyby.moment (route p) p.x.N t) 0 := by
  rw [PulseFlyby.nativeMoment]
  have h := (OpticalReflection.netSlope p.x t).sub_const
    (Carrier.net p.x.j 0 p.x.N t (Flyby.offset p.x.b))
  rw [show signal p.x t = _ from funext (planeLaw p.x t)]
  exact h

def light (p : Sample) :=
  (p.x.b:ℝ) * PulseFlyby.project (route p) (fun t =>
    deriv (signal p.x t) 0 / PulseFlyby.energy (route p) p.x.N t)

theorem lightLaw (p : Sample) : Passage.beam p = light p := by
  unfold light
  simp_rw [(receiver p _).deriv]
  change (p.x.b:ℝ) * PulseFlyby.turn (route p) p.x.N = _
  rw [PulseFlyby.direct,PulseFlyby.integrate]

open MatchedResponse (Reading)

variable {a : ℝ} (r : Reading a)
def body := MatchedResponse.center r.j a r.m r.N r.n +
  MatchedResponse.factor r.j r.n r.N *
    (MatchedResponse.driftLeak r.j a (r.m+r.N) - MatchedResponse.driftLeak r.j a r.m)

theorem bodyLaw : Passage.timed r.p r.n = body r :=
  MatchedResponse.fullCalibration r.p r.hj a r.m r.N r.hn r.same r.n

/-- Same measured units, with independent local corrections left signed. -/
theorem identity :
    r.L - 4*r.K = (1 / Real.sqrt 2) * (light r.p - body r) + (r.dL - 4*r.dK) := by
  have sm : Passage.Smooth r.p.p := by
    rw [r.same]
    exact (Passage.recordData r.hj a 0 r.m r.N r.hn).1
  unfold MatchedResponse.Reading.L MatchedResponse.Reading.K
  rw [Passage.opticalLaw r.p r.align,Passage.matterLaw r.p r.align sm,lightLaw,bodyLaw r]
  ring

/-- Test on the actual tandem launch. The contrast sum vanishes for
a dark exterior endpoint, independently of the other endpoint. -/
theorem dark (j i l : CubicSite) (N : ℕ) (s : ℝ)
    (h : PulseFront.tip j N < depth i) :
    historySum (setup j) s N i l = 0 := by
  have z := PulseFront.outside j i N s (by have := abs_nonneg (lateral i - lateral j); omega)
  have e (k : ℕ) (hk : k ≤ N) : skew (wave (setup j) s) k i l = 0 := by
    have p : wave (setup j) s k i = 0 := (z k hk).1
    have q : wave (setup j) s (k+1) i = 0 := (z k hk).2
    simp [skew,p,q,dotR]
  apply Finset.sum_eq_zero
  intro k hk
  have b := Finset.mem_range.mp hk
  have g := step (setup j) s k i l
  rw [e (k+1) b,e k b.le,zero_add] at g
  rw [← g,mul_zero]

theorem nonzeroBoundary (j : CubicSite) (hj : 0 < lateral j) :
    deriv (signal (PulseTail.tandemShot j 2) (depth j+5)) 0 < 0 := by
  have h := PulseFront.signedMoment j 1 (depth j+5) (by unfold PulseFront.tip; omega)
  have e := h.sub_const (PulseFront.reading j 2 0 (depth j+5) (Flyby.offset (lateral j)))
  rw [show signal (PulseTail.tandemShot j 2) (depth j+5) = _ from
    funext (planeLaw (PulseTail.tandemShot j 2) (depth j+5))]
  refine lt_of_eq_of_lt e.deriv ?_
  exact div_neg_of_neg_of_pos (PulseFront.strictPlane j hj) (by norm_num)

/-- First time moment of the surviving force contrasts. -/
def first (r : Run) (s : ℝ) (N : ℕ) (i j : CubicSite) :=
  ∑ k ∈ Finset.range N, ((k:ℝ) + 1/2) * contrast (lit r s (k+1)) i j

def finalPair (r : Run) (s : ℝ) (N : ℕ) (i j : CubicSite) :=
  storage (wave r s) N i j + (N:ℝ) * skew (wave r s) N i j

theorem terminal (r : Run) (s : ℝ) (N : ℕ) (i j : CubicSite) :
    tail r s N i j + first r s N i j =
      finalPair r s N i j - (N:ℝ)*skew (wave r 0) 0 i j := by
  have h : skew (wave r s) 0 i j = skew (wave r 0) 0 i j := by
    unfold skew
    rw [OpticalReflection.fixedStart r s 0 (.inl rfl),
      OpticalReflection.fixedStart r s 1 (.inr rfl)]
  have w : historySum r s N i j + first r s N i j =
      (N:ℝ) * (skew (wave r s) N i j - skew (wave r s) 0 i j) := by
    rw [← prefixLaw,Finset.mul_sum,historySum,first,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  unfold tail finalPair
  rw [add_assoc,w,h]
  ring

def readChange (x : Shot) (t : ℤ)
    (f : Run → ℝ → ℕ → CubicSite → CubicSite → ℝ) (s : ℝ) :=
  Flyby.plane (screen x) t (Flyby.offset x.b) (fun i d =>
    c19Weight d * (f x.j s x.N i (nb i d) - f x.j 0 x.N i (nb i d)))

theorem timeMoment (x : Shot) (t : ℤ) (s : ℝ) :
    signal x t s = readChange x t finalPair s - readChange x t first s := by
  simp only [signal,readChange,Flyby.plane,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun d _ => ?_
  split
  · simp only [residual,← mul_sub]
    apply congrArg (Flyby.offset x.b i d * ·)
    apply congrArg (c19Weight d * ·)
    linarith only [terminal x.j s x.N i (nb i d),terminal x.j 0 x.N i (nb i d)]
  · ring

def clear (x : Shot) (t : ℤ) :=
  ∀ i ∈ screen x, ∀ d : C19Neighbor, t ≤ depth i ∧ depth (nb i d) < t →
    ∀ k ∈ ({i,nb i d} : Finset CubicSite),
      wave x.j 0 x.N k = 0 ∧ wave x.j 0 (x.N+1) k = 0

theorem pairZero {f g : ℝ → ℂ} {u v : ℂ} (a : HasDerivAt f u 0)
    (b : HasDerivAt g v 0) (z : f 0 = 0) (w : g 0 = 0) :
    HasDerivAt (fun s => dotR (f s) (g s)) 0 0 := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (a.fun_mul b.star)
  simpa [dotR,Function.comp_def,z,w] using h

theorem squareZero {f : ℝ → ℂ} {u : ℂ} (a : HasDerivAt f u 0) (z : f 0 = 0) :
    HasDerivAt (fun s => Complex.normSq (f s)) 0 0 := by
  simpa [dotR,z] using squaredResponse a

theorem finalZero (x : Shot) (t : ℤ) (h : clear x t) :
    HasDerivAt (readChange x t finalPair) 0 0 := by
  unfold readChange Flyby.plane
  have zz : (0:ℝ) = ∑ i ∈ screen x, ∑ _ : C19Neighbor, (0:ℝ) := by simp
  conv => arg 2; rw [zz]
  apply HasDerivAt.fun_sum
  intro i hi
  apply HasDerivAt.fun_sum
  intro d _
  by_cases k : t ≤ depth i ∧ depth (nb i d) < t
  · simp only [ite_eq_left k]
    obtain ⟨a,b⟩ := h i hi d k i (by simp)
    obtain ⟨c,e⟩ := h i hi d k (nb i d) (by simp)
    have u := OpticalReflection.response x.j x.N i
    have v := OpticalReflection.response x.j (x.N+1) i
    have y := OpticalReflection.response x.j x.N (nb i d)
    have z := OpticalReflection.response x.j (x.N+1) (nb i d)
    have s := (((squareZero y c).fun_sub (squareZero u a)).fun_add
      ((squareZero z e).fun_sub (squareZero v b))).div_const 4
    have m := ((pairZero v y b c).fun_sub (pairZero u z a e)).const_mul (x.N:ℝ)
    have p := (((s.fun_add m).sub_const (finalPair x.j 0 x.N i (nb i d))).const_mul
      (c19Weight d)).const_mul (Flyby.offset x.b i d)
    simpa only [zero_sub,sub_zero,zero_div,mul_zero,zero_add,finalPair,storage,skew] using p
  · simp only [ite_eq_right k]
    exact hasDerivAt_const _ _

/-- Only the control needs to vanish on the two final layers.
The weak-source derivative need not vanish there. -/
theorem clearedReceiver (p : Sample) (t : ℤ) (h : clear p.x t) :
    deriv (signal p.x t) 0 = -deriv (readChange p.x t first) 0 := by
  have f := (finalZero p.x t h).fun_sub (receiver p t)
  have e : (fun s => readChange p.x t finalPair s - signal p.x t s) =
      readChange p.x t first := by
    funext s
    rw [timeMoment]
    ring
  rw [e] at f
  rw [f.deriv,(receiver p t).deriv]
  ring

def forceReading (p : Sample) :=
  (p.x.b:ℝ) * PulseFlyby.project (route p) (fun t =>
    -deriv (readChange p.x t first) 0 / PulseFlyby.energy (route p) p.x.N t)

theorem clearedGap (h : ∀ t, PulseFlyby.onPath (route r.p) t → clear r.p.x t) :
    r.L - 4*r.K = (1 / Real.sqrt 2) * (forceReading r.p - body r) +
      (r.dL - 4*r.dK) := by
  have e : light r.p = forceReading r.p := by
    unfold light forceReading PulseFlyby.project
    dsimp only
    rw [clearedReceiver _ _ (h _ (.inl rfl)),clearedReceiver _ _ (h _ (.inr (.inl rfl))),
      clearedReceiver _ _ (h _ (.inr (.inr (.inl rfl)))),
      clearedReceiver _ _ (h _ (.inr (.inr (.inr rfl))))]
  rw [identity,e]


end LightDeflection.BondCancellation
