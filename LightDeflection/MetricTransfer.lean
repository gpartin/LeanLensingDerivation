import LightDeflection.CorePassage
import LightDeflection.CloudLag
noncomputable section
namespace LightDeflection.MetricTransfer
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Matter
open LightDeflection.Passage LightDeflection.Joint
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1800000

/-- Both layers of the candidate replace the corresponding values on A.
The exterior is the actual point history, including its matter population. -/
def splice (A : Patch) (w : History) (s : ℝ) (n : ℕ) : Q :=
  ⟨fun i => if i ∈ A then (w n).psi i else (history s n).psi i,
   fun i => if i ∈ A then (w n).chi i else (history s n).chi i⟩

def insertWave (A : Patch) (w : History) (s : ℝ) :=
  evolve (1/19) (splice A w s 0) (splice A w s 1)

variable {A D : Patch} {w : History} {s : ℝ}

theorem compact (A : Patch) (w : History) (h : Bath (history s)) :
    Dressed (insertWave A w s) (history s) A := by
  refine ⟨free _ _ _,h.free,h.axis,?_⟩
  intro i hi
  simp [same,insertWave,evolve,splice,hi]

theorem agree (h : Stage1.FreelyEvolves (1/19) w) (s : ℝ) (n : ℕ)
    (cover : reach D n ⊆ A) (i : CubicSite) (hi : i ∈ D) :
    same (insertWave A w s n) (w n) i ∧
    same (insertWave A w s (n+1)) (w (n+1)) i := by
  induction n generalizing i D with
  | zero =>
    have u : i ∈ A := cover hi
    simp [same,insertWave,evolve,splice,u]
  | succ n ih =>
    have e : reach (expand D) n ⊆ A := by
      have t (k : ℕ) : reach (expand D) k = reach D (k+1) := by
        induction k with
        | zero => rfl
        | succ m t => rw [reach,t]; rfl
      rwa [t]
    obtain ⟨x,y⟩ := ih e i (Finset.mem_union_left _ hi)
    refine ⟨y,?_⟩
    rw [forced h n]
    change same (advance (1/19) (insertWave A w s n) (insertWave A w s (n+1))) _ _
    apply locality _ x y
    intro d
    exact (ih e _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i,hi,Finset.mem_image.mpr ⟨d,Finset.mem_univ _,rfl⟩⟩))).2

theorem sameCharge {x y u v : Q} {i : CubicSite} (hx : same x u i) (hy : same y v i) :
    charge x y i = charge u v i := by
  simp only [charge,LeanGauge.Matter.charge,asState,hx.1,hy.1]

def link (w : History) (n : ℕ) (i : CubicSite) := charge (w n) (w (n+1)) i

theorem copied (h : Stage1.FreelyEvolves (1/19) w) (s : ℝ) (n : ℕ)
    (cover : reach D n ⊆ A) (i : CubicSite) (hi : i ∈ D) :
    link (insertWave A w s) n i = link w n i := by
  obtain ⟨x,y⟩ := agree h s n cover i hi
  exact sameCharge x y

/-- A cut protected by a full stencil at each sampled tick has identical
signed current. The surrounding source cannot affect this part yet. -/
theorem currentEq (h : Stage1.FreelyEvolves (1/19) w) (s : ℝ) (n : ℕ)
    (cover : reach D n ⊆ A) (i j : CubicSite) (hi : i ∈ D) (hj : j ∈ D) :
    flow (insertWave A w s (n+1)) i j = flow (w (n+1)) i j := by
  have p := (agree h s n cover i hi).2
  have q := (agree h s n cover j hj).2
  simp only [flowArea,W,p.1,p.2,q.1,q.2]

theorem noForceReading (h : Stage1.FreelyEvolves (1/19) w) (n : ℕ)
    (cover : reach D n ⊆ A) (i j : CubicSite) (hi : i ∈ D) (hj : j ∈ D) :
    HasDerivAt (fun σ => flow (insertWave A w σ (n+1)) i j) 0 0 := by
  apply (hasDerivAt_const (0:ℝ) (flow (w (n+1)) i j)).congr_of_eventuallyEq
  exact Eventually.of_forall fun σ => currentEq h σ n cover i j hi hj

theorem bathLink (i : CubicSite) (n : ℕ) :
    ∀ᶠ s : ℝ in 𝓝 0, link (history s) n i = dose i s / (1/19) := by
  filter_upwards [environment,bathMatter i 0,bathMatter i 1,popPositive i] with s h x y hp
  have z (m : ℕ) : charge (history s m) (history s (m+1)) i =
      charge (history s 0) (history s 1) i := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← ih,forced h.1.free m]
      apply sub_eq_zero.mp
      have u (k) : flow (history s (m+1)) i k = 0 := by
        rw [flowArea,axialArea (h.1.axis _ i)]
        simp
      change charge _ (advance (1/19) _ _) _ - _ = _
      rw [continuity]
      simp [u]
  rw [link,z]
  unfold charge LeanGauge.Matter.charge
  apply congrArg (fun t : ℝ => t / (1/19))
  simp [asState,LeanGauge.Matter.cross,Fin.sum_univ_three,
    (h.1.axis 0 i).2.2.1,(h.1.axis 0 i).2.2.2,x,y,tuned,Complex.mul_im,dose]
  linear_combination pitch i s * Real.sq_sqrt hp.le

theorem ambient (i : CubicSite) (n : ℕ) :
    link (history 0) n i = 19 * bath * S := by
  rw [(bathLink i n).self_of_nhds,dose,popZero,pitchZero]
  ring

theorem ambientFloor : 952 < 19 * bath * S := by
  have p : 0.802 ≤ S := by nlinarith [rangeU.1,Ssq,positiveS]
  have b := mul_le_mul Stability.bathRange.1 p (by norm_num) (by linarith [Stability.bathRange.1])
  linarith

/-- The archived 81-site box has positive site charges with sum below
259.07. A single control site already carries more than the whole box. -/
theorem deficit (n : ℕ) (i : CubicSite) (cap : link w n i ≤ 259.07) :
    excess w (history 0) n i < -692 := by
  change link w n i - link (history 0) n i < _
  rw [ambient]
  linarith only [cap,ambientFloor]

theorem raised (h : Bath (history s)) (n : ℕ) (i : CubicSite)
    (low : 16.5 ≤ ‖(w n).chi i 2‖) :
    0.5 < ‖(w n).chi i 2‖ - ‖(history s n).chi i 2‖ := by
  linarith only [low,(h.radius n i).2]

theorem lost (h : Stage1.FreelyEvolves (1/19) w) (n : ℕ)
    (cover : reach D n ⊆ A) (i : CubicSite) (hi : i ∈ D)
    (cap : link w n i ≤ 259.07) :
    excess (insertWave A w 0) (history 0) n i < -692 :=
  deficit _ _ (by rw [copied h 0 n cover i hi]; exact cap)

/-- Even when the wave reaches the interface, the full signed amount
stays negative. No restriction on the later forces or field amplitudes. -/
theorem conservedDeficit (A : Patch) (w : History) (cap : ∀ i ∈ A, link w 0 i ≤ 259.07)
    (n : ℕ) :
    Matter.moment (reach A n) (fun _ => 1) (insertWave A w 0) (history 0) n ≤
      -692 * (A.card:ℝ) := by
  have b := compact A w environment.self_of_nhds.1
  rw [bodyConserved b (Finset.Subset.refl _)]
  have e : (-692:ℝ) * A.card = ∑ _i ∈ A, (-692:ℝ) := by simp [mul_comm]
  rw [e]
  apply Finset.sum_le_sum
  intro i hi
  rw [one_mul]
  apply le_of_lt
  apply deficit
  simpa only [link,insertWave,evolve,charge,LeanGauge.Matter.charge,asState,splice,
    ite_eq_left hi] using cap i hi

/-- The same 9 by 3 by 3 quotient and orientation as the Metric
research certificate at 50ac832. Coordinates are lattice labels. -/
abbrev Torus := ZMod 9 × ZMod 3 × ZMod 3
abbrev Frame := State Torus

def project (i : CubicSite) : Torus := (↑(i 0), ↑(i 1), ↑(i 2))
def step (i : Torus) (d : C19Neighbor) : Torus :=
  (i.1 + ↑(c19Coord 0 d), i.2.1 + ↑(c19Coord 1 d), i.2.2 + ↑(c19Coord 2 d))

def periodic (q : Frame) : Q := ⟨q.psi ∘ project, q.chi ∘ project⟩

theorem neighbor (i : CubicSite) (d : C19Neighbor) :
    project (nb i d) = step (project i) d := by
  simp [project,step,nb,infiniteGeometry]

def stencilBox (f : Torus → C3) (i : Torus) : C3 :=
  fun k => ∑ d : C19Neighbor, (c19Weight d : ℂ) * (f i k - f (step i d) k)

theorem liftLap (f : Torus → C3) (i : CubicSite) :
    lap (f ∘ project) i = stencilBox f (project i) := by
  funext k
  unfold lap scalarC19Laplacian stencilBox
  apply Finset.sum_congr rfl
  intro d _
  simp only [Function.comp_apply,show project (infiniteGeometry.neighbor i d) = _ from neighbor i d]

def boxStep (x y : Frame) : Frame :=
  let g := stencilBox (fun i => wedge (y.chi i) (y.psi i))
  ⟨fun i => advanceRow (1/19) (x.psi i) (y.psi i) (kickP (y.psi i) (y.chi i) (g i)),
   fun i => advanceRow (1/19) (x.chi i) (y.chi i)
     (kickC (y.psi i) (y.chi i) (g i) (stencilBox y.chi i))⟩

theorem liftStep (x y : Frame) :
    periodic (boxStep x y) = advance (1/19) (periodic x) (periodic y) := by
  have t : W (periodic y) = (fun i => wedge (y.chi i) (y.psi i)) ∘ project := rfl
  unfold advance
  simp only [t,show (periodic y).chi = y.chi ∘ project from rfl,liftLap]
  rfl

def train (Y : ℕ → Frame) : History := fun n => periodic (Y n)
def boxCharge (Y : ℕ → Frame) (n : ℕ) (i : Torus) :=
  (∑ k, LeanGauge.Matter.cross ((Y n).psi i k) ((Y (n+1)).psi i k))/(1/19)

theorem trainLink (Y : ℕ → Frame) (n : ℕ) (i : CubicSite) :
    link (train Y) n i = boxCharge Y n (project i) := rfl

/-- Inputs from the separate Metric root proof. No existence postulate or
identification of the periodic solution with a Dirac particle. -/
structure Certified (Y : ℕ → Frame) : Prop where
  rows : ∀ n, Y (n+2) = boxStep (Y n) (Y (n+1))
  travel : ∀ n i, boxCharge Y (53+n) i = boxCharge Y n (i.1+1,i.2)
  chiTravel : ∀ n i, (Y (53+n)).chi i = (Y n).chi (i.1+1,i.2)
  chargePos : ∀ n i, 0 ≤ boxCharge Y n i
  chargeCap : ∀ n, ∑ i : Torus, boxCharge Y n i ≤ 259.07
  radius : ∀ n i, 16.5 ≤ ‖(Y n).chi i 2‖

variable {Y : ℕ → Frame}

theorem trainFree (h : Certified Y) : Stage1.FreelyEvolves (1/19) (train Y) := by
  intro n
  have e : train Y (n+2) = advance (1/19) (train Y n) (train Y (n+1)) := by
    unfold train
    rw [h.rows,liftStep]
  rw [e]
  exact native _ _ _

theorem cap (h : Certified Y) (n : ℕ) (i : CubicSite) :
    link (train Y) n i ≤ 259.07 := by
  rw [trainLink]
  exact (Finset.single_le_sum (f:=boxCharge Y n) (fun j _ => h.chargePos n j)
    (Finset.mem_univ (project i))).trans (h.chargeCap n)

def right (i : CubicSite) : CubicSite := ![i 0+1,i 1,i 2]

theorem target (i : CubicSite) :
    project (right i) = ((project i).1+1,(project i).2) := by
  simp [project,right]

/-- Exact travel for any fully covered block. A longer guarantee may
require a larger initial patch. Both fields are evolved, never reset. -/
theorem shifted (h : Certified Y) (s : ℝ) (n : ℕ)
    (cover : reach D (53+n) ⊆ A) (i : CubicSite) (hi : i ∈ D) (hr : right i ∈ D) :
    let q := insertWave A (train Y) s
    link q (53+n) i = link q n (right i) ∧
    (q (53+n)).chi i = (q n).chi (right i) := by
  intro q
  have c := (reachMono D (show n ≤ 53+n by omega)).trans cover
  have f := trainFree h
  constructor
  · unfold q
    rw [copied f s _ cover i hi,copied f s _ c _ hr,trainLink,trainLink,h.travel,target]
  · unfold q
    rw [(agree f s _ cover i hi).1.2,(agree f s _ c _ hr).1.2]
    change (Y (53+n)).chi (project i) = (Y n).chi (project (right i))
    rw [h.chiTravel,target]

theorem wrongSign (h : Certified Y) (A : Patch) (n : ℕ) :
    Matter.moment (reach A n) (fun _ => 1) (insertWave A (train Y) 0) (history 0) n ≤
      -692 * (A.card:ℝ) :=
  conservedDeficit A _ (fun i _ => cap h 0 i) n

theorem notPair (h : Certified Y) (A : Patch) {j : CubicSite} (hj : 0 < lateral j)
    (a v : ℝ) :
    amount A (insertWave A (train Y) 0) (history 0) ≠
    amount (Release.pairSet j) (runBody j a v 0) (history 0) := by
  have l : amount A (insertWave A (train Y) 0) (history 0) ≤ 0 :=
    (wrongSign h A 0).trans (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  have q : amount (Release.pairSet j) (runBody j a v 0) (history 0) =
      PairReflection.chargeSum j 0 := (chargePair (radialLink j).1 (driveAt j v) a).self_of_nhds
  rw [q]
  exact ne_of_lt (lt_of_le_of_lt l (PairReflection.positive hj))

/-- Net influx through the whole boundary. On a half-space cut of the
finite support, choose D large enough to include every active site on
that side. No unobserved face is silently discarded. -/
def influx (q : History) (D : Patch) (m : ℕ) :=
  (1/19) * ∑ k ∈ Finset.range 53, leak q D (m+k)

def held (q : History) (D : Patch) (n : ℕ) :=
  Matter.moment D (fun _ => 1) q (history 0) n

theorem block (h : Dressed w (history 0) A) (D : Patch) (m : ℕ) :
    influx w D m = held w D (m+53) - held w D m := by
  let f (k : ℕ) := held w D (m+k)
  have eq (k : ℕ) : (1/19)*leak w D (m+k) = f (k+1) - f k := by
    unfold f held
    rw [← Nat.add_assoc]
    exact (chargeBudget h D (m+k)).symm
  rw [influx,Finset.mul_sum]
  simp only [eq,Finset.sum_range_sub f,f,Nat.add_zero]

def rawPlane (w : History) (P : Patch) (m : ℕ) := ∑ i ∈ P, link w m i

theorem subtractPlane (w : History) (P : Patch) (m : ℕ) :
    held w P m = rawPlane w P m - P.card * (19*bath*S) := by
  have e (i : CubicSite) : excess w (history 0) m i = link w m i - 19*bath*S := by
    rw [← ambient i m]
    rfl
  simp [held,Matter.moment,e,Finset.sum_sub_distrib,rawPlane]

/-- D is the receiving side, P the adjacent plane. The error at the end
of the block equals influx minus the plane's *excess*, not its raw charge. -/
theorem shiftError (h : Dressed w (history 0) A) (m : ℕ)
    {P : Patch} (sep : Disjoint D P) :
    held w D (m+53) - held w (D ∪ P) m =
      influx w D m - rawPlane w P m + P.card * (19*bath*S) := by
  have add : held w (D ∪ P) m = held w D m + held w P m := Finset.sum_union sep
  rw [add,block h,subtractPlane w P]
  ring

/-- The archive's 3 by 3 plane and 53-tick current cannot both be retained
by an isolated left shift on this control. Allow changes everywhere,
including any sides of the observed patch. -/
theorem cutGap (h : Dressed w (history 0) A) (m : ℕ) {P : Patch}
    (sep : Disjoint D P) (nine : P.card = 9)
    (Q₀ J₀ : ℝ) (cert : Q₀ - J₀ < 7.638) :
    8560 < |held w D (m+53) - held w (D ∪ P) m| +
      |rawPlane w P m - Q₀| + |influx w D m - J₀| := by
  rw [shiftError h m sep,nine]
  norm_num
  have e := ambientFloor
  have a := le_abs_self (influx w D m - rawPlane w P m + 9 * (19*bath*S))
  have b := le_abs_self (rawPlane w P m - Q₀)
  have c := neg_le_abs (influx w D m - J₀)
  linarith only [a,b,c,cert,e]

/-- The certificate has matter on component zero and regulator on
component two. Test retaining the populated axial matter at the same
sites instead of erasing it. This is a compatibility test only. -/
def polar (x : Q) : Prop :=
  ∀ i, x.psi i 1 = 0 ∧ x.psi i 2 = 0 ∧ x.chi i 0 = 0 ∧ x.chi i 1 = 0

def retain (x : Q) (b : CubicSite → ℂ) : Q :=
  ⟨fun i => ![x.psi i 0,x.psi i 1,b i],x.chi⟩

theorem sameArea {y : Q} (p : polar y) (b : CubicSite → ℂ) :
    W (retain y b) = W y := by
  funext i k
  obtain ⟨_,_,u,v⟩ := p i
  fin_cases k <;> simp [W,wedge,retain,u,v]

theorem retainedLink {x y : Q} (px : polar x) (i : CubicSite)
    (b c : CubicSite → ℂ) :
    charge (retain x b) (retain y c) i =
      charge x y i + LeanGauge.Matter.cross (b i) (c i) / (1/19) := by
  simp [charge,LeanGauge.Matter.charge,LeanGauge.Matter.cross,asState,retain,
    Fin.sum_univ_three,(px i).2.1]
  ring

theorem restored (q : History) (n : ℕ) (p : polar (q n)) (i : CubicSite) (s : ℝ) :
    excess (fun t => retain (q t) (fun j => (history s t).psi j 2)) (history s) n i =
      link q n i := by
  rw [excess,retainedLink p,link]
  have z := gravityAxial s n i
  simp [charge,LeanGauge.Matter.charge,LeanGauge.Matter.cross,asState,Fin.sum_univ_three,
    z.2.2.1,z.2.2.2]

/-- The area current is unchanged, but the native on-site term changes.
At this update the error does not depend on the phase of the added field. -/
theorem correction (x y : Q) (p : polar y) (b c : CubicSite → ℂ) (i : CubicSite) :
    (advance (1/19) (retain x b) (retain y c)).psi i 0 =
    (advance (1/19) x y).psi i 0 - ↑(Complex.normSq (c i) / 361) * y.psi i 0 := by
  unfold advance
  rw [sameArea p]
  simp [advanceRow,kickP,c3Add,c3ScaleReal,retain,density,Fin.sum_univ_three,(p i).2.1]
  ring

theorem cannotRetain (f : Stage1.FreelyEvolves (1/19) w) (n : ℕ)
    (p : polar (w (n+1))) (i : CubicSite) (live : (w (n+1)).psi i 0 ≠ 0)
    (b : ℕ → CubicSite → ℂ) (present : b (n+1) i ≠ 0) :
    ¬ Stage1.FreelyEvolves (1/19) (fun t => retain (w t) (b t)) := by
  intro g
  have e := congrArg (fun z : Q => z.psi i 0) (forced g n)
  change (w (n+2)).psi i 0 = (advance (1/19) (retain (w n) (b n))
    (retain (w (n+1)) (b (n+1)))).psi i 0 at e
  rw [correction _ _ p,← forced f n] at e
  have a : 0 < Complex.normSq (b (n+1) i) := Complex.normSq_pos.mpr present
  have t : ((Complex.normSq (b (n+1) i)/361:ℝ):ℂ) ≠ 0 := by
    exact_mod_cast (show Complex.normSq (b (n+1) i)/361 ≠ 0 by positivity)
  exact mul_ne_zero t live (by linear_combination e)

/-- This excludes the literal superposition already at the first
interior update of the free control. -/
theorem controlCorrection (f : Stage1.FreelyEvolves (1/19) w) (p : polar (w 1))
    (i : CubicSite) :
    let q := fun t => retain (w t) (fun j => (history 0 t).psi j 2)
    (advance (1/19) (q 0) (q 1)).psi i 0 =
      (w 2).psi i 0 - ↑(bath / 361) * (w 1).psi i 0 ∧
    0.173 < bath / 361 ∧ bath / 361 < 0.178 := by
  intro q
  refine ⟨?_,by linarith [Stability.bathRange.1],by linarith [Stability.bathRange.2]⟩
  have e := (environment.self_of_nhds.2 1 i).2
  rw [popZero,← Complex.normSq_eq_norm_sq] at e
  unfold q
  rw [correction _ _ p,e,forced f 0]

theorem correctionChi (x y : Q) (p : polar y) (b c : CubicSite → ℂ) (i : CubicSite) :
    (advance (1/19) (retain x b) (retain y c)).chi i 2 =
    (advance (1/19) x y).chi i 2 - ↑(Complex.normSq (c i) / 361) * y.chi i 2 := by
  unfold advance
  rw [sameArea p]
  simp [advanceRow,kickC,c3Add,c3ScaleReal,retain,density,Fin.sum_univ_three,(p i).2.1,adj]
  ring

/-- Recompute the first update from the two retained initial layers.
The source enters through the actual rotating population. -/
def mixed (w : History) (s : ℝ) : History :=
  evolve (1/19) (retain (w 0) (fun i => (history s 0).psi i 2))
    (retain (w 1) (fun i => (history s 1).psi i 2))

theorem mixedStart (p : polar (w 0)) (s : ℝ) (i : CubicSite) :
    excess (mixed w s) (history s) 0 i = link w 0 i :=
  restored w 0 p i s

theorem sameFirstFlow (p : polar (w 1)) (s : ℝ) (i j : CubicSite) :
    flow (mixed w s 1) i j = flow (w 1) i j := by
  change flow (retain (w 1) (fun k => (history s 1).psi k 2)) i j = _
  rw [flowArea,flowArea,sameArea p]

theorem mixedRows (f : Stage1.FreelyEvolves (1/19) w) (p : polar (w 1))
    (i : CubicSite) :
    ∀ᶠ s : ℝ in 𝓝 0,
      (mixed w s 2).psi i 0 = (w 2).psi i 0 - ↑(pop s i / 361) * (w 1).psi i 0 ∧
      (mixed w s 2).chi i 2 = (w 2).chi i 2 - ↑(pop s i / 361) * (w 1).chi i 2 := by
  filter_upwards [environment] with s h
  have e := (h.2 1 i).2
  rw [← Complex.normSq_eq_norm_sq] at e
  change (advance (1/19) (retain (w 0) (fun k => (history s 0).psi k 2)) (retain (w 1) (fun k => (history s 1).psi k 2))).psi i 0 = _ ∧
    (advance (1/19) (retain (w 0) (fun k => (history s 0).psi k 2)) (retain (w 1) (fun k => (history s 1).psi k 2))).chi i 2 = _
  rw [correction _ _ p,correctionChi _ _ p,e,forced f 0]
  exact ⟨rfl,rfl⟩

def extra (s : ℝ) (i : CubicSite) := pop s i / 361

theorem extraSlope (i : CubicSite) :
    HasDerivAt (fun s => extra s i) (Modes.matterSlope i / 361) 0 := by
  have a : HasDerivAt (fun s => pop s i) (Modes.matterSlope i) 0 :=
    (Modes.allMatterRate i).congr_of_eventuallyEq (normMatter i).symm
  exact a.div_const _

/-- A stronger correction on the inward site. This is a local restoring
coefficient, not a measured acceleration of the moving charge center. -/
theorem stronger {j : CubicSite} (hj : 0 < lateral j) :
    0 < deriv (fun s => extra s j - extra s (Matter.outward j)) 0 := by
  obtain ⟨a,b,c⟩ := nearer hj
  rw [((extraSlope j).fun_sub (extraSlope (Matter.outward j))).deriv]
  simp only [Modes.matterSlope,ite_eq_right a,ite_eq_right b,zero_div,mul_zero,add_zero,P1]
  have t : 0 < 2*χref^2*Stage2.slope/361 := by norm_num [Stage2.slope,w]
  convert mul_pos t c using 1
  unfold dclock
  ring

/-- Apply both alternatives to one and the same input. The extra
hypotheses are the polarization and nonvanishing matter of the
archived wave. The first equality concerns the actual mixed evolution. -/
theorem alternatives (h : Certified Y) (p : ∀ n, polar (train Y n))
    (live : ∀ i, (train Y 1).psi i 0 ≠ 0) (A : Patch) (n : ℕ) (i : CubicSite)
    (s : ℝ) (bg : Bath (history s)) :
    let q := train Y
    Matter.moment (reach A n) (fun _ => 1) (insertWave A q 0) (history 0) n ≤
      -692 * (A.card:ℝ) ∧
    0.5 < ‖(q n).chi i 2‖ - ‖(history s n).chi i 2‖ ∧
    excess (mixed q s) (history s) 0 i = boxCharge Y 0 (project i) ∧
    ¬ Stage1.FreelyEvolves (1/19)
      (fun t => retain (q t) (fun j => (history s t).psi j 2)) := by
  intro q
  refine ⟨wrongSign h A n,raised (w:=q) bg n i (h.radius n (project i)),?_,?_⟩
  · exact mixedStart (p 0) s i
  · exact cannotRetain (trainFree h) 0 (p 1) i (live i)
      (fun t j => (history s t).psi j 2) (bg.present 1 i)

end LightDeflection.MetricTransfer
