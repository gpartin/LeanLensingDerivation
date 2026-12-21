import LightDeflection.Mobility
noncomputable section
namespace LightDeflection.Stability
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Matter
open LightDeflection.Passage
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1800000


def box (z : C3) (R : ℝ) := ∀ k, ‖z k‖ ≤ R

def bounded (x : Q) (R : ℝ) :=
  (∀ i, box (x.chi i) R) ∧ (∀ i, box (x.psi i) R)

theorem pairNorm {x y z t : ℂ} {B C : ℝ}
    (u : ‖x‖ ≤ B) (v : ‖y‖ ≤ C) (r : ‖z‖ ≤ B) (s : ‖t‖ ≤ C) :
    ‖x*y-z*t‖ ≤ 2*B*C := by
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul,show 2*B*C = B*C+B*C by ring]
  exact add_le_add (mul_le_mul u v (norm_nonneg _) ((norm_nonneg _).trans u))
    (mul_le_mul r s (norm_nonneg _) ((norm_nonneg _).trans r))

variable {x y : Q} {R : ℝ}

theorem areaBound (h : bounded y R) (i : CubicSite) :
    box (W y i) (2*R*R) := by
  intro k
  fin_cases k <;> simp [W,wedge] <;> exact pairNorm (h.1 i _) (h.2 i _) (h.1 i _) (h.2 i _)

theorem lapBound {f : CubicSite → C3} (h : ∀ i, box (f i) R) (i : CubicSite) :
    box (lap f i) (48*R) := by
  intro k
  unfold lap scalarC19Laplacian
  apply (norm_sum_le _ _).trans
  rw [show 48*R = (∑ d : C19Neighbor, c19Weight d) * (R+R) by rw [Carrier.total]; ring,
    Finset.sum_mul]
  apply Finset.sum_le_sum
  intro d _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Transport.weightPos d)]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (h _ _) (h _ _)))
    (Transport.weightPos d)

theorem adjBound {z : C3} (b : box z R) (h : bounded y R) (i : CubicSite) :
    box (adj z (lap (W y) i)) (192*R^3) := by
  have l := lapBound (areaBound h) i
  have p (k) : ‖star (z k)‖ ≤ R := by simpa using b k
  have m (k) : ‖-star (z k)‖ ≤ R := by rw [norm_neg]; exact p k
  rw [show 192*R^3 = 2*R*(48*(2*R*R)) by ring]
  intro k
  fin_cases k
  · exact pairNorm (m 1) (l 0) (p 2) (l 1)
  · exact pairNorm (p 0) (l 0) (p 2) (l 2)
  · simpa only [neg_mul,sub_neg_eq_add] using! pairNorm (p 0) (l 1) (m 1) (l 2)

theorem densityBox {z : C3} (h : box z R) : 0 ≤ density z ∧ density z ≤ 3*R^2 := by
  refine ⟨Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _,?_⟩
  have u (k) : Complex.normSq (z k) ≤ R^2 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (h k) _
  simp only [density,Fin.sum_univ_three]
  linarith [u 0,u 1,u 2]

theorem densityFloor (z : C3) (k : Fin 3) : ‖z k‖^2 ≤ density z := by
  rw [← Complex.normSq_eq_norm_sq]
  exact Finset.single_le_sum (f:=fun j => Complex.normSq (z j))
    (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ k)

/-- Isolate the on-site factors without discarding either neighbor force. -/
theorem psiStep (x y : Q) (i : CubicSite) (k : Fin 3) :
    361 * (advance (1/19) x y).psi i k =
    ((722 - (density (y.chi i)+density (y.psi i)):ℝ):ℂ) * y.psi i k -
      361 * x.psi i k - (2/361)*adj (y.chi i) (lap (W y) i) k := by
  simp only [advance,advanceRow,kickP,c3Add,c3ScaleReal]
  push_cast
  ring

theorem chiStep (x y : Q) (i : CubicSite) (k : Fin 3) :
    ((density (y.psi i)+w (density (y.chi i))-722:ℝ):ℂ) * y.chi i k =
      -(361 * (advance (1/19) x y).chi i k) - 361 * x.chi i k +
      (2/361)*adj (y.psi i) (lap (W y) i) k - 2*lap y.chi i k := by
  simp only [advance,advanceRow,kickC,c3Add,c3ScaleReal,w]
  push_cast
  ring

theorem steep {D : ℝ} (h : 915 ≤ D) : 10*D ≤ w D := by
  have z : 0 ≤ D-915 := by linarith
  have u := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 554)
    (show 554 ≤ D-19^2 by linarith) 4
  unfold w
  rw [pow_succ (D-19^2) 4]
  linarith only [h,mul_le_mul_of_nonneg_right u (by linarith : 0 ≤ D-19^2)]

def envelope (R : ℝ) := (361 + 7.1 * R^2)*R / 361

theorem envelopeLarge (r : 23 ≤ R) : 2*R ≤ envelope R := by
  unfold envelope
  have l : 361 ≤ 7.1 * R^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right l (by linarith : 0 ≤ R)]

theorem psiBound (old : bounded x R) (now : bounded y R) (r : 23 ≤ R)
    (i : CubicSite) (k : Fin 3) :
    ‖(advance (1/19) x y).psi i k‖ ≤ envelope R := by
  obtain ⟨ca,cb⟩ := densityBox (now.1 i)
  obtain ⟨pa,pb⟩ := densityBox (now.2 i)
  have t : |722 - (density (y.chi i)+density (y.psi i))| ≤ 6 * R^2 := by
    rw [abs_le]
    constructor <;> nlinarith
  have u := congrArg norm (psiStep x y i k)
  have l := (le_of_eq u).trans ((norm_sub_le _ _).trans
    (add_le_add_left (norm_sub_le _ _) _))
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_div,Complex.norm_ofNat] at l
  have f := mul_le_mul t (now.2 i k) (norm_nonneg _) (by positivity)
  have a := adjBound (now.1 i) now i k
  unfold envelope
  linarith only [l,f,old.2 i k,a,pow_nonneg (by linarith : 0 ≤ R) 3]

theorem chiGrowth (old : bounded x R) (now : bounded y R) (r : 23 ≤ R)
    (i : CubicSite) (k : Fin 3) (peak : ‖y.chi i k‖ = R)
    (high : 915 ≤ density (y.chi i)) :
    envelope R ≤ ‖(advance (1/19) x y).chi i k‖ := by
  have u := congrArg norm (chiStep x y i k)
  have l := (le_of_eq u).trans ((norm_sub_le _ _).trans
    (add_le_add_left ((norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)) _))
  have v := steep high
  have p := (densityBox (now.2 i)).1
  have t : 0 ≤ density (y.psi i)+w (density (y.chi i))-722 := by linarith
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_div,Complex.norm_ofNat,
    norm_neg,abs_of_nonneg t,peak] at l
  have a := adjBound (now.2 i) now i k
  have d := densityFloor (y.chi i) k
  rw [peak] at d
  have b : 8.2*R^2 + 1540 ≤ density (y.psi i)+w (density (y.chi i)) := by
    linarith only [v,p,d,high]
  unfold envelope
  have z : 0 ≤ R := by linarith
  linarith only [l,old.1 i k,a,lapBound now.1 i k,mul_le_mul_of_nonneg_right b z,
    pow_nonneg z 3]

/-- A compactly prepared control agrees with the rotating bath outside
the finite propagation region, so any large χ peak is attained. -/
theorem maximum {q : History} {A : Patch} (h : Dressed q (history 0) A)
    (m : ℕ) (i : CubicSite) (k : Fin 3) (hi : 16 ≤ ‖(q m).chi i k‖) :
    ∃ l : CubicSite, ∃ u : Fin 3,
      ‖(q m).chi i k‖ ≤ ‖(q m).chi l u‖ ∧ ∀ j, box ((q m).chi j) ‖(q m).chi l u‖ := by
  let D := (insert i (reach A m)) ×ˢ (Finset.univ : Finset (Fin 3))
  let f : CubicSite × Fin 3 → ℝ := fun e => ‖(q m).chi e.1 e.2‖
  have a : (i,k) ∈ D := by simp [D]
  obtain ⟨⟨l,u⟩,_,best⟩ := Finset.exists_max_image D f ⟨_,a⟩
  refine ⟨l,u,best _ a,?_⟩
  intro j b
  by_cases g : j ∈ reach A m
  · exact best (j,b) (by simp [D,g])
  · have e := (footprint h.body h.background h.support m j g).1.2
    apply le_trans _ (hi.trans (best _ a))
    rw [e]
    have z := gravityAxial 0 m j
    have r := (environment.self_of_nhds.1.radius m j).2
    fin_cases b
    · simp [z.1]
    · simp [z.2.1]
    · exact r.le

def Trigger (x y : Q) (R : ℝ) : Prop :=
  23 ≤ R ∧ bounded x R ∧ bounded y R ∧ ∃ i k, ‖y.chi i k‖ = R ∧ 915 ≤ density (y.chi i)

theorem nextPeak {q : History} {A : Patch} (h : Dressed q (history 0) A)
    (m : ℕ) (t : Trigger (q m) (q (m+1)) R) :
    ∃ S : ℝ, 2*R ≤ S ∧ Trigger (q (m+1)) (q (m+2)) S := by
  obtain ⟨r,old,b,i,k,x,z⟩ := t
  have g : 2*R ≤ ‖(q (m+2)).chi i k‖ := by
    rw [forced h.body m]
    exact (envelopeLarge r).trans (chiGrowth old b r i k x z)
  obtain ⟨j,u,p,y⟩ := maximum h (m+2) i k (by linarith)
  have inc := g.trans p
  refine ⟨_,inc,by linarith,⟨fun l a => (b.1 l a).trans (by linarith),
    fun l a => (b.2 l a).trans (by linarith)⟩,⟨y,?_⟩,j,u,rfl,?_⟩
  · intro l a
    apply le_trans _ p
    rw [forced h.body m]
    exact (psiBound old b r l a).trans (chiGrowth old b r i k x z)
  · exact le_trans (by nlinarith : 915 ≤ ‖(q (m+2)).chi j u‖^2) (densityFloor _ u)

theorem amplification {q : History} {A : Patch} (h : Dressed q (history 0) A)
    {m : ℕ} (t : Trigger (q m) (q (m+1)) R) (n : ℕ) :
    ∃ S : ℝ, 2^n*R ≤ S ∧ Trigger (q (m+n)) (q (m+n+1)) S := by
  induction n with
  | zero => exact ⟨R,by simp,t⟩
  | succ n ih =>
    obtain ⟨s,b,z⟩ := ih
    obtain ⟨u,l,v⟩ := nextPeak h _ z
    refine ⟨u,?_,v⟩
    rw [pow_succ]
    linarith only [l,b]

/-- The scale comes from the exact same two-layer pair, including the
longitudinal increment that matches the charge of the two fields. -/
def headroom := χref + bath*S/(χref*LeanMetric.alpha.im)

theorem phaseCap : LeanMetric.alpha.im ≤ 0.388 := by
  obtain ⟨_,_,_,_,u,v,_⟩ := LeanMetric.reference_data
  let m := LeanMetric.massA LeanMetric.radius0 LeanMetric.pop0
  change 55 < m at u
  change m < 56 at v
  have h : Real.sqrt (m*(1-(1/19)^2*m/4)) ≤ 7.37 := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> nlinarith
  change 1/19 * Real.sqrt (m*(1-(1/19)^2*m/4)) ≤ 0.388
  linarith

theorem bathRange : 62.5 ≤ bath ∧ bath ≤ 64 := by norm_num [bath,Stage2.slope,w]

theorem headLower : 23.6 ≤ headroom := by
  have y := LeanMetric.reference_rotors.2.2.2.1
  have p : 0.802 ≤ S := by nlinarith [rangeU.1,Ssq,positiveS]
  have b := mul_le_mul bathRange.1 p (by norm_num) (by linarith [bathRange.1])
  rw [headroom,← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  linarith [phaseCap]

theorem unitAlpha : ‖LeanMetric.alpha‖ = 1 := by
  have e := congrArg norm LeanMetric.reference_rotors.1
  change ‖star LeanMetric.alpha * LeanMetric.alpha‖ = ‖(1:ℂ)‖ at e
  rw [norm_one,norm_mul,norm_star] at e
  nlinarith [norm_nonneg LeanMetric.alpha]

theorem bathCap (n : ℕ) (i : CubicSite) : ‖(history 0 n).psi i 2‖ ≤ 8 := by
  have y := (environment.self_of_nhds.2 n i).2
  rw [popZero] at y
  nlinarith [bathRange.2]

theorem bathBox (n : ℕ) : bounded (history 0 n) 16 := by
  constructor <;> intro i k
  · obtain ⟨a,b,_⟩ := gravityAxial 0 n i
    fin_cases k
    · simp [a]
    · simp [b]
    · exact (environment.self_of_nhds.1.radius n i).2.le
  · obtain ⟨_,_,a,b⟩ := gravityAxial 0 n i
    fin_cases k
    · simp [a]
    · simp [b]
    · exact (bathCap n i).trans (by norm_num)

theorem offsetBound (i : CubicSite) (u : ℝ) (h : |u| ≤ 1/4) :
    ‖offsetP i 0 u‖ ≤ 12 := by
  have l : Real.sqrt bath ≤ 8 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [bathRange.2]⟩
  have s : |S| ≤ 1 := by rw [abs_of_pos positiveS]; nlinarith [Ssq,rangeU.2,positiveS]
  unfold offsetP
  rw [pitchZero,popZero]
  apply (norm_sub_le _ _).trans
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have t := mul_le_mul (mul_le_mul_of_nonneg_left s (by norm_num : (0:ℝ) ≤ 2)) h
    (abs_nonneg _) (by norm_num)
  linarith only [l,mul_le_mul t (bathCap 1 i) (norm_nonneg _) (by norm_num)]

variable (j : CubicSite) (a v : ℝ)

def peakSize (a : ℝ) := max |a| headroom

theorem atPair (i : CubicSite) (inside : i ∈ Release.pairSet j) :
    (runBody j a v 0 2).chi i = ![(a:ℂ),0,LeanMetric.alpha^2 * (headroom:ℂ)] := by
  have h := (followPair (Release.pairSet j) (driveAt j v) a
    environment.self_of_nhds.1 i).2
  change (runBody j a v 0 2).chi i = _ at h
  rw [h,ite_eq_left inside,ite_eq_left inside]
  simp only [supplement,dose,pitchZero,popZero,rad,radius,zero_mul,sub_zero,headroom]

theorem pairBox (hv : |v| ≤ 1/4) : bounded (runBody j a v 0 2) (peakSize a) := by
  have e : 23.6 ≤ peakSize a := headLower.trans (le_max_right _ _)
  constructor
  · intro i k
    by_cases g : i ∈ Release.pairSet j
    · rw [atPair j a v i g]
      fin_cases k
      · simp [peakSize]
      · simp; linarith
      · have p : 0 ≤ headroom := by linarith [headLower]
        simp [peakSize,norm_pow,unitAlpha,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg p]
    · have h := (followPair (Release.pairSet j) (driveAt j v) a
        environment.self_of_nhds.1 i).2
      change (runBody j a v 0 2).chi i = _ at h
      rw [h,ite_eq_right g,ite_eq_right g]
      fin_cases k <;> norm_num [norm_mul,norm_pow,unitAlpha,Complex.norm_real,
        Real.norm_eq_abs,rad,radius] <;> linarith
  · intro i k
    have h := (followPair (Release.pairSet j) (driveAt j v) a
      environment.self_of_nhds.1 i).1
    change (runBody j a v 0 2).psi i = _ at h
    rw [h]
    have f : ‖if i ∈ Release.pairSet j then offsetP i 0 (driveAt j v i) else 0‖ ≤ 12 := by
      split
      · apply offsetBound
        unfold driveAt
        split
        · exact hv
        · norm_num
      · norm_num
    fin_cases k
    · simp; linarith
    · simp; linarith
    · exact (norm_sub_le _ _).trans ((add_le_add (bathCap 2 i) f).trans (by linarith))

theorem triggered (hv : |v| ≤ 1/4) (high : 915 ≤ a^2 + headroom^2) :
    Trigger (runBody j a v 0 1) (runBody j a v 0 2) (peakSize a) := by
  have e : 23.6 ≤ peakSize a := headLower.trans (le_max_right _ _)
  have y := bathBox 1
  refine ⟨by linarith,⟨fun i k => (y.1 i k).trans (by linarith),
    fun i k => (y.2 i k).trans (by linarith)⟩,pairBox j a v hv,?_⟩
  have c := atPair j a v j (by simp [Release.pairSet])
  have d : 915 ≤ density ((runBody j a v 0 2).chi j) := by
    rw [c]
    simpa [density,Fin.sum_univ_three,Complex.normSq_eq_norm_sq,norm_mul,norm_pow,unitAlpha,
      Complex.norm_real,Real.norm_eq_abs,sq_abs] using high
  have p : 0 ≤ headroom := by linarith [headLower]
  rcases le_total |a| headroom with u|u
  · exact ⟨j,2,by simp [c,peakSize,max_eq_right u,norm_pow,unitAlpha,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p],d⟩
  · exact ⟨j,0,by simp [c,peakSize,max_eq_left u],d⟩

theorem fixedGrowth (hv : |v| ≤ 1/4) (high : 915 ≤ a^2 + headroom^2) (n : ℕ) :
    ∃ i k, 2^n * peakSize a ≤ ‖(runBody j a v 0 (n+2)).chi i k‖ := by
  have h := pairDressed (Release.pairSet j) (driveAt j v) a environment.self_of_nhds.1
  obtain ⟨r,b,_,_,_,i,k,p,_⟩ := amplification h (m:=1) (triggered j a v hv high) n
  rw [← p,Nat.add_comm 1 n] at b
  exact ⟨i,k,b⟩

theorem referenceSize (ha : 19 ≤ |a|) : 915 ≤ a^2 + headroom^2 := by
  have t := pow_le_pow_left₀ (by norm_num) ha 2
  rw [sq_abs] at t
  nlinarith [headLower]

/-- Positions, observation times and push sizes are allowed to vary.
The transverse preparation a remains fixed. -/
theorem noUniformControl (ha : 915 ≤ a^2 + headroom^2)
    (site : ℕ → CubicSite) (push : ℕ → ℝ) (hv : ∀ n, |push n| ≤ 1/4)
    (time : ℕ → ℕ) (long : Tendsto time atTop atTop) (B : ℝ) :
    ∀ᶠ n in atTop, ∃ i, B < density ((runBody (site n) a (push n) 0 (time n + 2)).chi i) := by
  have l := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp long
  filter_upwards [l.eventually (eventually_gt_atTop (max B 1))] with n e
  change max B 1 < (2:ℝ) ^ time n at e
  obtain ⟨i,k,d⟩ := fixedGrowth (site n) a (push n) (hv n) ha (time n)
  refine ⟨i,lt_of_lt_of_le ?_ (densityFloor _ k)⟩
  have r : 1 ≤ peakSize a := by
    apply le_trans _ (show headroom ≤ peakSize a from le_max_right _ _)
    linarith [headLower]
  have b := (le_mul_of_one_le_right (by positivity : 0 ≤ (2:ℝ) ^ time n) r).trans d
  nlinarith [(le_max_left B 1).trans_lt e,(le_max_right B 1).trans_lt e]

/-- A fixed charge and an arbitrarily slow but strictly moving launch
do not imply stable free travel. No change of amplitude with time. -/
theorem slowLaunch (hj : 0 < lateral j) (ha : 19 ≤ |a|) {ε : ℝ} (he : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 1/4 ∧
      0 < amount (Release.pairSet j) (runBody j a u 0) (history 0) ∧
      0 < speedAfter (Matter.outward j) j inwardChart a u 0 ∧
      speedAfter (Matter.outward j) j inwardChart a u 0 < ε ∧
      ∀ n : ℕ, ∃ i k, 2^n * peakSize a ≤ ‖(runBody j a u 0 (n+2)).chi i k‖ := by
  have t := mobile (a:=a) (by intro e; rw [e,abs_zero] at ha; norm_num at ha)
  let u := min (1/4) (ε/(2*mobility a))
  have hu : 0 < u := lt_min (by norm_num) (by positivity)
  obtain ⟨l,r,_⟩ := nearer hj
  have z := (chargePair (radialLink j).1 (driveAt j u) a).self_of_nhds
  have vel := freeSpeed (radialLink j).1 l r (radialLink j).2 a u
  refine ⟨u,hu,min_le_left _ _,?_,?_,?_,fixedGrowth j a u ?_ (referenceSize a ha)⟩
  · unfold runBody Release.pairSet
    rw [z]
    have := (positiveDose l).self_of_nhds
    have := (positiveDose r).self_of_nhds
    positivity
  · rw [vel]; exact mul_pos t hu
  · rw [vel]
    have d := (le_div_iff₀ (by positivity : 0 < 2*mobility a)).mp
      (show u ≤ ε/(2*mobility a) from min_le_right _ _)
    linarith
  · rw [abs_of_pos hu]; exact min_le_left _ _

/-- Convert peak growth to the native potential evaluated on the very
same layers, with no assumption of energy conservation by the stepper. -/
theorem onSiteFloor (p c : C3) (d : 915 ≤ density c) :
    density c ≤ Stage1.onsite p c := by
  have b := steep d
  have k : 0 ≤ density p := Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
  have u : density c ≤ w (density c) * (density c - 361) / 12 := by
    linarith only [d,mul_le_mul b (show 2 ≤ density c - 361 by linarith)
      (by norm_num) (by linarith)]
  have t : w (density c) * (density c - 361) / 12 =
      V37Substrate.radialWell (density c) := by
    unfold w V37Substrate.radialWell V37Substrate.chi0
    ring
  rw [t] at u
  unfold Stage1.onsite
  linarith only [u,mul_nonneg (by linarith : 0 ≤ density c) k,sq_nonneg (density p)]

theorem energyFloor (x y : Q) (i : CubicSite) (high : 915 ≤ density (x.chi i)) :
    density (x.chi i) ≤ Stage2.nativeEnergy x y i := by
  have n (z : C3) : 0 ≤ density z := Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
  unfold Stage2.nativeEnergy
  apply (onSiteFloor _ _ high).trans
  apply le_add_of_le_of_nonneg
  · exact le_add_of_nonneg_left (div_nonneg (add_nonneg (n _) (n _)) (by norm_num))
  · apply Finset.sum_nonneg
    intro d _
    unfold Stage1.bond
    have p := Transport.weightPos d
    exact add_nonneg (mul_nonneg (div_nonneg p (by positivity)) (n _))
      (mul_nonneg (div_nonneg p (by norm_num)) (n _))

set_option maxHeartbeats 250000 in
theorem largeSite (x y : Q) (i : CubicSite) (B : ℝ)
    (h : max 915 (max B ((19*B)^2)) < density (x.chi i)) :
    B < V37CycleClockLoad.clock x i ∧ B < Stage1.onsite (x.psi i) (x.chi i) ∧
      B < Stage2.nativeEnergy x y i := by
  rw [max_lt_iff,max_lt_iff] at h
  refine ⟨?_,h.2.1.trans_le (onSiteFloor (x.psi i) (x.chi i) h.1.le),
    h.2.1.trans_le (energyFloor x y i h.1.le)⟩
  change B < Real.sqrt (density (x.chi i)) / 19
  rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 19),mul_comm]
  exact Real.lt_sqrt_of_sq_lt h.2.2


def exceeds (B : ℝ) (x y : Q) : Prop :=
  ∃ i, B < V37CycleClockLoad.clock x i ∧ B < Stage1.onsite (x.psi i) (x.chi i) ∧
    B < Stage2.nativeEnergy x y i

theorem readLarge (x y : Q) (B : ℝ)
    (h : ∃ i, max 915 (max B ((19*B)^2)) < density (x.chi i)) :
    exceeds B x y := by
  obtain ⟨i,u⟩ := h
  exact ⟨i,largeSite x y i B u⟩

set_option maxHeartbeats 350000 in
theorem nativeFailure (ha : 915 ≤ a^2 + headroom^2)
    (site : ℕ → CubicSite) (push : ℕ → ℝ) (hv : ∀ n, |push n| ≤ 1/4)
    (time : ℕ → ℕ) (long : Tendsto time atTop atTop) (B : ℝ) :
    ∀ᶠ n in atTop, exceeds B
      (runBody (site n) a (push n) 0 (time n + 2)) (runBody (site n) a (push n) 0 (time n + 3)) :=
  (noUniformControl a ha site push hv time long (max 915 (max B ((19*B)^2)))).mono
    (fun n => readLarge (runBody (site n) a (push n) 0 (time n + 2))
      (runBody (site n) a (push n) 0 (time n + 3)) B)

end LightDeflection.Stability
