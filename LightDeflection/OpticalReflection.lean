import LightDeflection.PairReflection
noncomputable section
namespace LightDeflection.OpticalReflection
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.Joint
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1800000

/-- The full populated experiment, with the launch held fixed as source strength varies. -/
def wave (r : Run) (s : ℝ) : Modes.Field := Carrier.amp (lit r s)

def drive (r : Run) (s : ℝ) : Modes.Field := fun n i =>
  let q := lit r s (n+1)
  (Wave.tick:ℂ)^2 * (Carrier.forcing q i + 2*bonds i (fun l => q.chi l 0))

def sensitivity (r : Run) : Modes.Field := fun n i => deriv (fun s => drive r s n i) 0

variable (r : Run)

theorem evolveStep (s : ℝ) (i : CubicSite) (n : ℕ) :
    wave r s (n+2) i = 2*wave r s (n+1) i - wave r s n i + drive r s n i := by
  have h : Stage1.FreelyEvolves Wave.tick (lit r s) := launched _ _ _ _ _
  unfold wave Carrier.amp drive
  rw [forced h n]
  simp only [advance,advanceRow,Carrier.kickSplit]

theorem fixedStart (s : ℝ) (n : ℕ) (h : n = 0 ∨ n = 1) :
    wave r s n = wave r 0 n := by
  funext i
  rcases h with rfl|rfl
  · exact (Joint.sameSeed r s i).1
  · exact (Joint.sameSeed r s i).2

theorem regularWave (n : ℕ) (i : CubicSite) :
    DifferentiableAt ℝ (fun s => wave r s n i) 0 :=
  (packetSmooth r.a r.e r.A r.c n).1 i 0

/- Extend the tandem recurrence from ForceTangent to arbitrary launches. -/
attribute [local irreducible] wave drive

theorem slopeStep (n : ℕ) (i : CubicSite) :
    let x := fun k => deriv (fun s => wave r s k i) 0
    x (n+2) = 2 * x (n+1) - x n + sensitivity r n i := by
  have e : (fun s => drive r s n i) = fun s =>
      wave r s (n+2) i - (2*wave r s (n+1) i - wave r s n i) := by
    funext s; rw [evolveStep]; ring
  have d := (regularWave r (n+2) i).hasDerivAt.fun_sub
    (((regularWave r (n+1) i).hasDerivAt.const_mul 2).fun_sub (regularWave r n i).hasDerivAt)
  dsimp only [sensitivity]
  rw [e,d.deriv]
  ring

theorem response (n : ℕ) (i : CubicSite) :
    HasDerivAt (fun s => wave r s n i) (twiceSummed (sensitivity r) n i) 0 := by
  let x := fun k => deriv (fun s => wave r s k i) 0
  have start (k : ℕ) (h : k = 0 ∨ k = 1) : x k = 0 := by
    have e : (fun s => wave r s k i) = fun _ : ℝ => wave r 0 k i :=
      funext fun s => congrFun (fixedStart r s k h) i
    unfold x
    rw [e,deriv_const]
  have v (k : ℕ) : x (k+1) - x k = ∑ m ∈ Finset.range k, sensitivity r m i := by
    induction k with
    | zero => simp [start 0 (.inl rfl),start 1 (.inr rfl)]
    | succ k ih =>
      have st : x (k+2) = 2 * x (k+1) - x k + sensitivity r k i := slopeStep r k i
      rw [Finset.sum_range_succ,← ih,st]; ring
  have e : twiceSummed (sensitivity r) n i = x n := by
    cases n with
    | zero => simp [twiceSummed,start 0 (.inl rfl)]
    | succ n =>
      simp only [twiceSummed,Nat.add_sub_cancel,← v]
      have t := Finset.sum_range_sub (fun k => x (k+1)) n
      simpa only [start 1 (.inr rfl),sub_zero] using t
  rw [e]
  exact (regularWave r n i).hasDerivAt


/-- First variation on one time diagonal and its reverse. -/
def link (f g : Modes.Field) (n : ℕ) (i j : CubicSite) : ℝ :=
  (2 * dotR (f (n+1) j - f n i) (g (n+1) j - g n i) -
   2 * dotR (f n j - f (n+1) i) (g n j - g (n+1) i))/4

def transfer (f g : Modes.Field) (N : ℕ) : Flyby.Bond := fun i d =>
  ∑ n ∈ Finset.range N, c19Weight d *
    (link f g n i (nb i d) + link f g (n+1) i (nb i d))

def scan (D : Patch) (b : ℤ) (N : ℕ) (t : ℤ) (f g : Modes.Field) :=
  Flyby.plane D t (offset b) (transfer f g N)

variable {f : ℝ → Modes.Field} {g : Modes.Field}
  (h : ∀ n i, HasDerivAt (fun s => f s n i) (g n i) 0)

include h in
theorem linkSlope (n : ℕ) (i j : CubicSite) :
    HasDerivAt (fun s => Modes.imbalance (f s n i) (f s (n+1) i)
      (f s n j) (f s (n+1) j)) (link (f 0) g n i j) 0 :=
  ((squaredResponse ((h (n+1) j).fun_sub (h n i))).fun_sub
    (squaredResponse ((h n j).fun_sub (h (n+1) i)))).div_const 4

include h in
theorem scanSlope (D : Patch) (b : ℤ) (N : ℕ) (t : ℤ) :
    HasDerivAt (fun s => Modes.moment D b N t (f s)) (scan D b N t (f 0) g) 0 := by
  unfold Modes.moment scan Flyby.plane
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro d _
  by_cases k : t ≤ depth i ∧ depth (nb i d) < t
  · simp only [k]
    apply HasDerivAt.const_mul
    unfold Modes.accumulated transfer
    apply HasDerivAt.fun_sum
    intro n _
    simp only [squareCurrent]
    exact ((linkSlope h n i (nb i d)).fun_add
      (linkSlope h (n+1) i (nb i d))).const_mul _
  · simp only [k,ite_false]
    exact hasDerivAt_const _ _

theorem scanAdd (D : Patch) (b : ℤ) (N : ℕ) (t : ℤ) (u v w : Modes.Field) :
    scan D b N t u (v+w) = scan D b N t u v + scan D b N t u w := by
  have l (n i j) : link u (v+w) n i j = link u v n i j + link u w n i j := by
    simp [link,dotR,Complex.mul_re]
    ring
  unfold scan Flyby.plane
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro d _
  split
  · rw [← mul_add]
    congr 1
    simp only [transfer,← Finset.sum_add_distrib,l]
    apply Finset.sum_congr rfl
    intro n _
    ring
  · ring

variable (x : Shot)

def screen := reach x.j.A (x.N+1)

theorem screenSym : Dynamic.reflected x.b (screen x) = screen x := by
  have h (m : ℕ) : ∀ i ∈ reach x.j.A m, mirror x.b i ∈ reach x.j.A m := by
    induction m with
    | zero =>
      intro i hi
      have l := (flipMember x.b x.j.A i).mpr hi
      rw [x.sym] at l
      exact l
    | succ m ih => exact PairReflection.expandMirror ih
  ext i
  have l : mirror x.b i ∈ screen x ↔ i ∈ screen x :=
    ⟨fun z => by simpa only [twice,screen] using h (x.N+1) _ z,h (x.N+1) _⟩
  simpa only [twice] using (flipMember x.b (screen x) (mirror x.b i)).trans l

theorem control : evenPart x.b (wave x.j 0) = wave x.j 0 := by
  funext n i
  have m : lit x.j 0 n = viewed x.b (lit x.j 0 n) := by
    simpa only [lit,x.sym] using packetMirror x.j.a x.j.e x.j.A x.j.c (b:=x.b) (s:=0) (Or.inr rfl) n
  have e : wave x.j 0 n i = wave x.j 0 n (mirror x.b i) := by
    unfold wave
    exact congrArg (fun y : Q => y.chi i 0) m
  unfold evenPart
  rw [← e]
  ring

theorem symmetricNull (t : ℤ) :
    scan (screen x) x.b x.N t (wave x.j 0) (evenPart x.b (twiceSummed (sensitivity x.j))) = 0 := by
  have d (n i) : HasDerivAt (fun s => evenPart x.b (wave x.j s) n i)
      (evenPart x.b (twiceSummed (sensitivity x.j)) n i) 0 :=
    ((response x.j n i).fun_add (response x.j n (mirror x.b i))).div_const 2
  have k := scanSlope (f:=fun s => evenPart x.b (wave x.j s)) d (screen x) x.b x.N t
  have z : (fun s => Modes.moment (screen x) x.b x.N t (evenPart x.b (wave x.j s))) =
      fun _ : ℝ => (0 : ℝ) := by
    funext s
    apply parityZero (screenSym x) x.N t
    left
    funext n i
    simp [reflectedField,evenPart,twice,add_comm]
  rw [control,z] at k
  exact k.unique (hasDerivAt_const _ _)

def asymmetric := twiceSummed (oddPart x.b (sensitivity x.j))

theorem splitDrive :
    twiceSummed (sensitivity x.j) = evenPart x.b (twiceSummed (sensitivity x.j)) + asymmetric x := by
  have a : asymmetric x = oddPart x.b (twiceSummed (sensitivity x.j)) := by
    funext n i
    simp only [asymmetric,twiceSummed,oddPart,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_sub_distrib]
  rw [a]
  funext n i
  simp only [Pi.add_apply,evenPart,oddPart]
  ring

theorem netSlope (t : ℤ) :
    HasDerivAt (fun s => Carrier.net x.j s x.N t (offset x.b))
      (scan (screen x) x.b x.N t (wave x.j 0) (asymmetric x)) 0 := by
  have k := scanSlope (f:=wave x.j) (response x.j) (screen x) x.b x.N t
  rw [splitDrive x,scanAdd,symmetricNull,zero_add] at k
  simpa only [Modes.moment,screen,wave,nativeReadout,Carrier.net] using k

def read (t : ℤ) :=
  scan (screen x) x.b x.N t (wave x.j 0) (asymmetric x) / Carrier.net x.j 0 x.N t mass

theorem readEq (t : ℤ) : Passage.reading x.j x.b t x.N = read x t := by
  rw [← Passage.exactReading x 0 t,Joint.planeRate,read]
  have a : (fun s => Flyby.plane (reach x.j.A (x.N+1)) t (offset x.b) (linkRecord 0 (lit x.j s) x.N)) =
      (fun s => Carrier.net x.j s x.N t (offset x.b)) := funext fun s => (Joint.planeEq 0 _ _ _ _ _).symm
  rw [a,(netSlope x t).deriv]

def direction {y : Shot} (u : Span y) :=
  (read y u.hi - read y u.lo) / Flyby.separation u.lo u.hi

def turn (p : Sample) := (p.x.b:ℝ) * (direction p.incoming - direction p.outgoing)

theorem turnEq (p : Sample) : Passage.beam p = turn p := by
  simp only [Passage.beam,Passage.spanTurn,turn,direction,readEq p.x]

open LightDeflection.Passage

theorem comparison {j : CubicSite} (hj : 0 < lateral j) (a v : ℝ) (m N : ℕ) (hn : 0 < N)
    (p : Sample) {n : ℕ} (h : Ranging.Aligned p n) (same : p.p = record hj a v m N hn)
    (ω c u w : ℝ) :
    Release.conversion n * (optical p ω - c * material p) =
      (1 / Real.sqrt 2) * (turn p -
        (c/4) * (Ranging.baseline p.p)^2 * (Receiver.legTime 76 n / Ranging.rate)^2 *
        (19 / PairReflection.chargeSum j 0) * (PairReflection.signal j a v (m+N) u - PairReflection.signal j a v m w) / N) := by
  rw [← turnEq]
  exact PairReflection.comparison hj a v m N hn p h same ω c u w

/-- A signed response with two independent squared-size budgets.
Absolute weights are used only for the budgets. -/
structure Estimate (m a c : ℝ) : Prop where
  left : 0 ≤ a
  right : 0 ≤ c
  bound : ∀ z : ℝ, 0 ≤ z → 2*z*|m| ≤ z^2*a+c

namespace Estimate
variable {m a c n d e : ℝ}

theorem product (h : Estimate m a c) : m^2 ≤ a*c := by
  have k := PairReflection.squarePrice (M:=m/361) h.left h.right (by
    intro z hz
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<361)]
    linarith only [h.bound z hz])
  rwa [show (361:ℝ)*(m/361)=m by ring] at k

theorem empty : Estimate 0 0 0 := by
  exact ⟨le_rfl,le_rfl,by simp⟩

theorem combine (h : Estimate m a c) (k : Estimate n d e) : Estimate (m+n) (a+d) (c+e) := by
  refine ⟨add_nonneg h.left k.left,add_nonneg h.right k.right,?_⟩
  intro z hz
  have b := mul_le_mul_of_nonneg_left (abs_add_le m n) (show 0 ≤ 2*z by positivity)
  linarith only [b,h.bound z hz,k.bound z hz]

theorem scale (h : Estimate m a c) (w : ℝ) : Estimate (w*m) (|w| * a) (|w| * c) := by
  refine ⟨mul_nonneg (abs_nonneg _) h.left,mul_nonneg (abs_nonneg _) h.right,?_⟩
  intro z hz
  rw [abs_mul]
  linarith only [mul_le_mul_of_nonneg_left (h.bound z hz) (abs_nonneg w)]

theorem diff (h : Estimate m a c) (k : Estimate n d e) : Estimate (m-n) (a+d) (c+e) := by
  simpa [sub_eq_add_neg] using h.combine (k.scale (-1))

theorem total {ι : Type} {s : Finset ι} {p q r : ι → ℝ}
    (h : ∀ i ∈ s, Estimate (p i) (q i) (r i)) :
    Estimate (∑ i ∈ s, p i) (∑ i ∈ s, q i) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using empty
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).combine (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem diagonal (u v : ℂ) : Estimate (dotR u v) (Complex.normSq u) (Complex.normSq v) := by
  refine ⟨Complex.normSq_nonneg _,Complex.normSq_nonneg _,?_⟩
  intro z _
  rcases le_total 0 (dotR u v) with h|h
  · rw [abs_of_nonneg h]
    simp [dotR,Complex.normSq_apply,Complex.mul_re]
    linarith only [sq_nonneg (z*u.re-v.re),sq_nonneg (z*u.im-v.im)]
  · rw [abs_of_nonpos h]
    simp [dotR,Complex.normSq_apply,Complex.mul_re]
    linarith only [sq_nonneg (z*u.re+v.re),sq_nonneg (z*u.im+v.im)]

end Estimate

def size (u : Modes.Field) (n : ℕ) (i j : CubicSite) :=
  (1/2:ℝ)*(Complex.normSq (u (n+1) j-u n i) + Complex.normSq (u n j-u (n+1) i))

theorem linkBound (u v : Modes.Field) (n : ℕ) (i j : CubicSite) :
    Estimate (link u v n i j) (size u n i j) (size v n i j) := by
  have e := ((Estimate.diagonal (u (n+1) j-u n i) (v (n+1) j-v n i)).diff
    (Estimate.diagonal (u n j-u (n+1) i) (v n j-v (n+1) i))).scale (1/2)
  rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)] at e
  unfold link size
  convert e using 1
  ring

def energy (u : Modes.Field) (N : ℕ) : Flyby.Bond := fun i d =>
  ∑ n ∈ Finset.range N, |c19Weight d| * (size u n i (nb i d) + size u (n+1) i (nb i d))

def cost (t : ℤ) (u : Modes.Field) :=
  Flyby.plane (screen x) t (fun i d => |offset x.b i d|) (energy u x.N)

theorem scanBound (t : ℤ) (u v : Modes.Field) :
    Estimate (scan (screen x) x.b x.N t u v) (cost x t u) (cost x t v) := by
  unfold scan cost Flyby.plane
  apply Estimate.total
  intro i _
  apply Estimate.total
  intro d _
  split
  · apply Estimate.scale
    unfold transfer energy
    apply Estimate.total
    intro n _
    exact ((linkBound u v n i (nb i d)).combine (linkBound u v (n+1) i (nb i d))).scale _
  · exact Estimate.empty

def normalized (t : ℤ) (u : Modes.Field) :=
  |(Carrier.net x.j 0 x.N t mass)⁻¹| * cost x t u

theorem readBound (t : ℤ) :
    Estimate (read x t) (normalized x t (wave x.j 0)) (normalized x t (asymmetric x)) := by
  rw [read,div_eq_inv_mul]
  exact (scanBound x t _ _).scale _

def spanCost {y : Shot} (u : Span y) (v : Modes.Field) :=
  |(Flyby.separation u.lo u.hi)⁻¹| * (normalized y u.hi v + normalized y u.lo v)

theorem directionBound {y : Shot} (u : Span y) :
    Estimate (direction u) (spanCost u (wave y.j 0)) (spanCost u (asymmetric y)) := by
  rw [direction,div_eq_inv_mul]
  exact ((readBound y u.hi).diff (readBound y u.lo)).scale _

def budget (p : Sample) (v : Modes.Field) :=
  |(p.x.b:ℝ)| * (spanCost p.incoming v + spanCost p.outgoing v)

/-- The signed response cannot be sustained by symmetric excitation alone.
The same readout, baseline and all four denominators enter the budgets. -/
theorem beamBound (p : Sample) :
    (Passage.beam p)^2 ≤ budget p (wave p.x.j 0) * budget p (asymmetric p.x) := by
  rw [turnEq]
  exact (((directionBound p.incoming).diff (directionBound p.outgoing)).scale (p.x.b:ℝ)).product

def product (p : Sample) := budget p (wave p.x.j 0) * budget p (asymmetric p.x)

theorem physicalBound (p : Sample) {n : ℕ} (h : Ranging.Aligned p n) (ω : ℝ) :
    2*(Release.conversion n * optical p ω)^2 ≤ product p := by
  rw [product,opticalLaw p h, mul_pow,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  convert beamBound p using 1
  ring

/-- A necessary test on every aligned family on which the stated limits hold.
No preselected relation between source distance and receiver placement. -/
theorem necessary {ι : Type} {l : Filter ι} {p : ι → Sample} {n : ι → ℕ}
    (ha : ∀ᶠ i in l, Ranging.Aligned (p i) (n i)) {K c ω : ℝ}
    (hm : Tendsto (fun i => Release.conversion (n i) * material (p i)) l (𝓝 K))
    (hd : Tendsto (fun i => Release.conversion (n i) * (optical (p i) ω - c*material (p i)))
      l (𝓝 0)) {d : ℝ} (below : d < 2*(c*K)^2) :
    ∀ᶠ i in l, d < product (p i) := by
  have ht : Tendsto (fun i => Release.conversion (n i) * optical (p i) ω) l (𝓝 (c*K)) := by
    have h := hd.add (hm.const_mul c)
    rw [zero_add] at h
    exact h.congr fun i => by ring
  filter_upwards [ha,((ht.pow 2).const_mul 2).eventually (lt_mem_nhds below)] with i a b
  exact lt_of_lt_of_le b (physicalBound (p i) a ω)

/-- A strictly smaller upper bound, even on a recurrent subsequence, rules
out the candidate four for that alignment and calibration. -/
theorem excludesFour {ι : Type} {l : Filter ι} {p : ι → Sample} {n : ι → ℕ}
    (ha : ∀ᶠ i in l, Ranging.Aligned (p i) (n i)) {K : ℝ} (hK : 0 < K)
    (hm : Tendsto (fun i => Release.conversion (n i) * material (p i)) l (𝓝 K))
    {ε : ℝ} (gap : 0 < ε) (low : ∃ᶠ i in l, product (p i) ≤ (32-ε)*K^2) (ω : ℝ) :
    ¬ Tendsto (fun i => Release.conversion (n i) * (optical (p i) ω - 4*material (p i)))
      l (𝓝 0) := by
  intro hd
  have b : (32-ε)*K^2 < 2*(4*K)^2 := by
    linarith only [show 0 < ε*K^2 by positivity]
  obtain ⟨i,lo,hi⟩ := (low.and_eventually (necessary ha hm hd b)).exists
  exact (not_lt_of_ge lo) hi

end LightDeflection.OpticalReflection
