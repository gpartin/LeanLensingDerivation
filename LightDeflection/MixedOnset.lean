import LightDeflection.MetricTransfer
noncomputable section
namespace LightDeflection.MixedOnset
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Matter
open LightDeflection.MetricTransfer
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 2000000

/-- Keep the original transverse pair on A and the background matter
everywhere. Outside A both fields start in the matched point history. -/
def packet (A : Patch) (w : History) (s : ℝ) := insertWave A (mixed w s) s

def initial (A : Patch) (w : History) := ∑ i ∈ A, link w 0 i
def signal (A : Patch) (w : History) (s : ℝ) :=
  Matter.drift (expand A) inwardChart (packet A w s 2)
def acceleration (A : Patch) (w : History) (s : ℝ) :=
  accel (Matter.center inwardChart A (packet A w s) (history s)) 0

variable {A : Patch} {w : History} {s : ℝ}

theorem valid (A : Patch) (w : History) (h : Bath (history s)) :
    Dressed (packet A w s) (history s) A := compact A (mixed w s) h

theorem amountEq (p : polar (w 0)) (A : Patch) (s : ℝ) :
    amount A (packet A w s) (history s) = initial A w := by
  unfold amount Matter.moment initial
  apply Finset.sum_congr rfl
  intro i hi
  rw [one_mul,← mixedStart p s i]
  simp [excess,charge,LeanGauge.Matter.charge,asState,packet,insertWave,splice,evolve,hi]

theorem firstArea (p : polar (w 1)) (A : Patch) (s : ℝ) (i : CubicSite) :
    W (packet A w s 1) i = if i ∈ A then W (w 1) i else 0 := by
  by_cases hi : i ∈ A
  · rw [ite_eq_left hi,← congrFun (sameArea p (fun j => (history s 1).psi j 2)) i]
    simp [W,packet,insertWave,mixed,splice,evolve,hi]
  · rw [ite_eq_right hi,← axialArea (gravityAxial s 1 i)]
    simp [W,packet,insertWave,splice,evolve,hi]

theorem firstDrift (p : polar (w 1)) (A D : Patch) (s : ℝ) :
    Matter.drift D inwardChart (packet A w s 1) =
      Matter.drift D inwardChart (packet A w 0 1) := by
  simp only [Matter.drift,flowArea,firstArea p]

theorem shell (h : Bath (history s)) (A : Patch) (w : History) :
    Matter.drift (reach A 2) inwardChart (packet A w s 2) = signal A w s := by
  symm
  unfold signal Matter.drift
  apply Finset.sum_subset (reachMono A (show 1 ≤ 2 by decide))
  intro i _ hi
  apply Finset.sum_eq_zero
  intro d _
  have z := offLink (valid A w h) (n:=1) (Finset.Subset.refl _) hi (nb i d)
  rw [flowRev,z,neg_zero,mul_zero]

theorem compare (p : polar (w 0)) (q : polar (w 1)) (pos : 0 < initial A w)
    (h : Bath (history s)) :
    acceleration A w s - acceleration A w 0 =
      (signal A w s - signal A w 0) / ((1/19)*initial A w) := by
  have eq (t : ℝ) (b : Bath (history t)) :
      acceleration A w t = (signal A w t -
        Matter.drift (reach A 2) inwardChart (packet A w 0 1)) / ((1/19)*initial A w) := by
    have nz : amount A (packet A w t) (history t) ≠ 0 := by rw [amountEq p]; exact pos.ne'
    rw [acceleration,bodyAcceleration (valid _ _ b) nz (Finset.Subset.refl _),
      amountEq p,shell b,firstDrift q A _ t]
  rw [eq s h,eq 0 environment.self_of_nhds.1,← sub_div,sub_sub_sub_cancel_right]

/-- A finite certificate for the projected weak derivative. The right
side can include an arbitrary weighted sum of off-pole harmonic rows. -/
theorem negative {b : ℤ} (hb : 0 < b) (E : Patch)
    (inside : ∀ i ∈ E, lateral i < b ∧ i ≠ 0) (c t : Shape)
    (upper : ∀ i ∈ E, c i ≤ 0) (strict : ∃ i ∈ E, c i < 0)
    {v : ℝ} (estimate : v ≤ ∑ i ∈ E, (c i * greenDiff b i +
      t i * radialLaplacian infiniteGeometry (greenDiff b) i)) : v < 0 := by
  have z (i) (hi : i ∈ E) : radialLaplacian infiniteGeometry (greenDiff b) i = 0 := by
    rw [greenEquation hb i (inside i hi).1,ite_eq_right (inside i hi).2]
  have g (i) (hi : i ∈ E) : 0 < greenDiff b i := sub_pos.mpr (greenOrder hb i (inside i hi).1)
  apply lt_of_le_of_lt estimate
  apply Finset.sum_neg'
  · intro i hi
    rw [z i hi,mul_zero,add_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (upper i hi) (g i hi).le
  · obtain ⟨i,hi,h⟩ := strict
    refine ⟨i,hi,?_⟩
    rw [z i hi,mul_zero,add_zero]
    exact mul_neg_of_neg_of_pos h (g i hi)

theorem outward (p : polar (w 0)) (q : polar (w 1)) (pos : 0 < initial A w)
    {v : ℝ} (h : HasDerivAt (signal A w) v 0) (hv : v < 0) :
    deriv (acceleration A w) 0 < 0 ∧
    ∀ᶠ s : ℝ in 𝓝[>] 0, acceleration A w s < acceleration A w 0 := by
  have d : HasDerivAt (acceleration A w) (v / ((1/19)*initial A w)) 0 := by
    apply (((h.sub_const (signal A w 0)).div_const ((1/19)*initial A w)).add_const
      (acceleration A w 0)).congr_of_eventuallyEq
    filter_upwards [environment] with s hs
    exact (sub_eq_iff_eq_add.mp (compare p q pos hs.1))
  have n : v / ((1/19)*initial A w) < 0 := div_neg_of_neg_of_pos hv (by positivity)
  refine ⟨d.deriv.symm ▸ n,?_⟩
  filter_upwards [d.tendsto_slope_zero_right.eventually (gt_mem_nhds n), self_mem_nhdsWithin]
    with s hs hpos
  have a : 0 < s := hpos
  change s⁻¹ * (acceleration A w (0+s) - acceleration A w 0) < 0 at hs
  rw [zero_add] at hs
  by_contra! he
  exact not_lt_of_ge (mul_nonneg (inv_nonneg.mpr a.le) (sub_nonneg.mpr he)) hs

/-- The data of a retained wave have no middle vector component and
no transverse regulator before the first update. -/
def shape (x : Q) : Prop := ∀ i, x.psi i 1 = 0 ∧ x.chi i 0 = 0 ∧ x.chi i 1 = 0

theorem shapes (p : polar (w 0)) (q : polar (w 1)) (A : Patch) (s : ℝ) :
    shape (packet A w s 0) ∧ shape (packet A w s 1) := by
  constructor <;> intro i
  · obtain ⟨u,_,v,z⟩ := p i
    have g := gravityAxial s 0 i
    by_cases h : i ∈ A <;>
      simp [packet,insertWave,evolve,splice,mixed,retain,h,u,v,z,g.1,g.2.1,g.2.2.2]
  · obtain ⟨u,_,v,z⟩ := q i
    have g := gravityAxial s 1 i
    by_cases h : i ∈ A <;>
      simp [packet,insertWave,evolve,splice,mixed,retain,h,u,v,z,g.1,g.2.1,g.2.2.2]

def nextW (x y : Q) (i : CubicSite) : ℂ :=
  let u := y.psi i 0
  let c := y.chi i 2
  let b := y.psi i 2
  let g := lap (W y) i 1
  let t := (↑(density (y.psi i) + density (y.chi i)) : ℂ)
  let v := (↑(density (y.psi i) + Stage2.w (density (y.chi i))) : ℂ)
  let u' := 2*u - x.psi i 0 + (-t*u + 2*star c*g/361)/361
  let b' := 2*b - x.psi i 2 - t*b/361
  let c' := 2*c - x.chi i 2 + (-v*c + 2*star u*g/361 - 2*lap y.chi i 2)/361
  let z' := -2*star b*g/361^2
  z'*b' - c'*u'

theorem component {x y : Q} (p : shape x) (q : shape y) (i : CubicSite) :
    W (advance (1/19) x y) i = ![0,nextW x y i,0] := by
  have a (d : Fin 3) (hd : d ≠ 1) : lap (W y) i d = 0 := by
    have e (j : CubicSite) : W y j d = 0 := by
      obtain ⟨h,k,l⟩ := q j
      fin_cases d <;> simp [W,wedge,h,k,l] at hd ⊢
    unfold lap scalarC19Laplacian
    simp [e]
  have l : lap y.chi i 1 = 0 := by
    have r (j) := (q j).2.2
    simp [lap,scalarC19Laplacian,r]
  obtain ⟨a0,b0,c0⟩ := p i
  obtain ⟨a1,b1,c1⟩ := q i
  have z := a 0 (by decide)
  have t := a 2 (by decide)
  have e1 : (advance (1/19) x y).psi i 0 =
      2*y.psi i 0 - x.psi i 0 + (-((density (y.psi i) + density (y.chi i) : ℝ):ℂ)*y.psi i 0 +
        2*star (y.chi i 2)*lap (W y) i 1/361)/361 := by
    simp [advance,advanceRow,kickP,adj,c3Add,c3ScaleReal,z,t,b1,c1]
    ring
  have e2 : (advance (1/19) x y).psi i 2 =
      2*y.psi i 2 - x.psi i 2 - ((density (y.psi i) + density (y.chi i) : ℝ):ℂ)*y.psi i 2/361 := by
    simp [advance,advanceRow,kickP,adj,c3Add,c3ScaleReal,z,t,b1,c1]
    ring
  have e3 : (advance (1/19) x y).chi i 0 =
      -2*star (y.psi i 2)*lap (W y) i 1/361^2 - 2*lap y.chi i 0/361 := by
    simp [advance,advanceRow,kickC,adj,c3Add,c3ScaleReal,z,t,a1,b1,b0]
    ring
  have l0 : lap y.chi i 0 = 0 := by
    have r (j) := (q j).2.1
    simp [lap,scalarC19Laplacian,r]
  rw [l0,mul_zero,zero_div,sub_zero] at e3
  have e4 : (advance (1/19) x y).chi i 2 =
      2*y.chi i 2 - x.chi i 2 + (-((density (y.psi i) + Stage2.w (density (y.chi i)) : ℝ):ℂ)*y.chi i 2 +
        2*star (y.psi i 0)*lap (W y) i 1/361 - 2*lap y.chi i 2)/361 := by
    simp [advance,advanceRow,kickC,adj,c3Add,c3ScaleReal,z,t,a1,Stage2.w]
    ring
  have p1 : (advance (1/19) x y).psi i 1 = 0 := by
    simp [advance,advanceRow,kickP,adj,c3Add,c3ScaleReal,z,t,a1,a0]
  have r1 : (advance (1/19) x y).chi i 1 = 0 := by
    simp [advance,advanceRow,kickC,adj,c3Add,c3ScaleReal,z,t,l,c0,c1]
  funext k
  rw [W]
  fin_cases k <;> simp [wedge,p1,r1,e1,e2,e3,e4,nextW,-one_div]

theorem projected (p : polar (w 0)) (q : polar (w 1)) (A : Patch) (s : ℝ) :
    let f := nextW (packet A w s 0) (packet A w s 1)
    signal A w s = ∑ i ∈ expand A, ∑ d : C19Neighbor,
      (inwardChart (nb i d)-inwardChart i)*c19Weight d *
        (-(1/361)*(star (f i)*f (nb i d)).im) := by
  intro f
  have z (i) : W (packet A w s 2) i = ![0,f i,0] :=
    component (shapes p q A s).1 (shapes p q A s).2 i
  simp [signal,Matter.drift,flowArea,z,Fin.sum_univ_three]

theorem launchRegular (A : Patch) (w : History) (n : ℕ) :
    regular (fun s => packet A w s n) := by
  have start (k : ℕ) : regular (fun s =>
      splice A (fun m => retain (w m) (fun i => (history s m).psi i 2)) s k) := by
    obtain ⟨a,b⟩ := orbitSmooth k
    constructor
    · intro i j
      by_cases hi : i ∈ A
      · simp [splice,retain,hi]
      · simpa only [splice,ite_eq_right hi] using a i j
    · intro i j
      by_cases hi : i ∈ A
      · fin_cases j <;> simp [splice,retain,hi]
        exact b i 2
      · simpa only [splice,ite_eq_right hi] using b i j
  induction n using Nat.twoStepInduction with
  | zero => exact start 0
  | one => exact start 1
  | more n u v =>
    exact nextSmooth (x:=fun s => packet A w s n) (y:=fun s => packet A w s (n+1)) u v

def rate (A : Patch) (w : History) (i : CubicSite) (k : Fin 3) :=
  deriv (fun s => W (packet A w s 2) i k) 0

def coefficient (A : Patch) (w : History) :=
  let f := W (packet A w 0 2)
  let r := rate A w
  ∑ i ∈ expand A, ∑ d : C19Neighbor,
    (inwardChart (nb i d)-inwardChart i)*c19Weight d *
      (-(1/361)*∑ k, (star (r i k)*f (nb i d) k + star (f i k)*r (nb i d) k).im)

set_option maxHeartbeats 300000 in
theorem slopeEq (A : Patch) (w : History) :
    HasDerivAt (fun t => signal A w t) (coefficient A w) 0 := by
  have h := areaSmooth (x:=fun s => packet A w s 2) (launchRegular A w 2)
  simp only [signal,Matter.drift,flowArea,coefficient,rate]
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro d _
  apply HasDerivAt.const_mul
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro k _
  exact PairReflection.localVariation (h i k) (h (nb i d) k)

/-- Certificate interface. External interval checks bound the mixed
coefficient for each centered start, including all boundary links. -/
theorem verdict (p : polar (w 0)) (q : polar (w 1)) (pos : 0 < initial A w)
    {b : ℤ} (hb : 0 < b) (E : Patch)
    (inside : ∀ i ∈ E, lateral i < b ∧ i ≠ 0) (c t : Shape)
    (upper : ∀ i ∈ E, c i ≤ 0) (strict : ∃ i ∈ E, c i < 0)
    (estimate : coefficient A w ≤ ∑ i ∈ E, (c i * greenDiff b i +
      t i * radialLaplacian infiniteGeometry (greenDiff b) i)) :
    deriv (acceleration A w) 0 < 0 ∧
    ∀ᶠ s : ℝ in 𝓝[>] 0, acceleration A w s < acceleration A w 0 :=
  outward p q pos (slopeEq A w) (negative hb E inside c t upper strict estimate)

theorem positionStart (p : polar (w 0)) (A : Patch) (s : ℝ) :
    Matter.center inwardChart A (packet A w s) (history s) 0 =
      (∑ i ∈ A, inwardChart i * link w 0 i) / initial A w := by
  rw [Matter.center,amountEq p,reach,Matter.moment]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [← mixedStart p s i]
  simp [excess,charge,LeanGauge.Matter.charge,asState,packet,insertWave,splice,evolve,hi]

def position (A : Patch) (w : History) (s : ℝ) :=
  Matter.center inwardChart A (packet A w s) (history s)

theorem positionOne (p : polar (w 0)) (q : polar (w 1)) (A : Patch) (h : Bath (history s)) :
    position A w s 1 = position A w 0 1 := by
  have e (t : ℝ) (b : Bath (history t)) := bodyVelocity (valid A w b)
    (n:=0) (Finset.Subset.refl _) inwardChart
  have g := e s h
  have j := e 0 environment.self_of_nhds.1
  rw [amountEq p,firstDrift q A _ s,positionStart p] at g
  rw [amountEq p,positionStart p] at j
  unfold position
  exact sub_left_inj.mp (g.trans j.symm)

theorem positionTwo (p : polar (w 0)) (q : polar (w 1)) (pos : 0 < initial A w)
    (h : coefficient A w < 0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, position A w s 2 < position A w 0 2 := by
  filter_upwards [(outward p q pos (slopeEq A w) h).2,
    environment.filter_mono nhdsWithin_le_nhds] with s hs b
  have a := positionOne p q A b.1
  unfold acceleration accel at hs
  have t := (div_lt_div_iff_of_pos_right (by norm_num [Matter.H] : 0 < Matter.H)).mp hs
  rw [positionStart p,positionStart p] at t
  unfold position at a ⊢
  norm_num only [Nat.zero_add] at t
  linarith only [a,t]

end LightDeflection.MixedOnset
