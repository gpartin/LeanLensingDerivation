import LightDeflection.OpticalReflection
noncomputable section
namespace LightDeflection.Escape
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Matter
open LightDeflection.Passage LightDeflection.Stability
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1800000

/-- Measure the two full vector densities on different scales. -/
def level (q : Q) (i : CubicSite) :=
  max (density (q.chi i)/748) (density (q.psi i)/1475)

theorem nonneg (x : C3) : 0 ≤ density x :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem cap {q : Q} {i : CubicSite} {B : ℝ} (h : level q i ≤ B) :
    density (q.chi i) ≤ 748*B ∧ density (q.psi i) ≤ 1475*B := by
  obtain ⟨a,b⟩ := max_le_iff.mp h
  constructor <;> linarith

theorem gram (x y : C3) : density (wedge x y) ≤ density x * density y := by
  have a : density x * density y - density (wedge x y) = Complex.normSq (pairC x y) := by
    simp [density,wedge,pairC,Fin.sum_univ_succ,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
    ring
  exact sub_nonneg.mp (by rw [a]; exact Complex.normSq_nonneg _)

theorem pairLower (x y : C3) : -(density x + density y) ≤ 2*(pairC x y).re := by
  have a := nonneg (x+y)
  simp [density,pairC,Fin.sum_univ_succ,Complex.normSq_apply,Complex.mul_re] at a ⊢
  linarith

/-- The worst signed contribution of one area link occurs halfway
between zero and the neighboring area. -/
theorem halfLink (x y : C3) :
    -density y ≤ 4*(pairC x (fun k => x k - y k)).re := by
  have a := nonneg (fun k => 2*x k - y k)
  simp [density,pairC,Fin.sum_univ_succ,Complex.normSq_apply,Complex.mul_re] at a ⊢
  linarith

theorem areaFloor {q : Q} {B : ℝ} (h : ∀ j, level q j ≤ B) (i : CubicSite) :
    -(6*(748*B)*(1475*B)) ≤ (pairC (W q i) (lap (W q) i)).re := by
  have b (j) : density (W q j) ≤ (748*B)*(1475*B) := by
    obtain ⟨u,v⟩ := cap (h j)
    exact (gram _ _).trans (mul_le_mul u v (nonneg _) ((nonneg _).trans u))
  suffices (∑ d : C19Neighbor, c19Weight d * (-((748*B)*(1475*B)))) ≤
      4*(pairC (W q i) (lap (W q) i)).re by
    rw [← Finset.sum_mul,Carrier.total] at this
    linarith
  unfold pairC lap scalarC19Laplacian
  simp only [Finset.mul_sum,Complex.re_sum]
  rw [Finset.sum_comm (s := Finset.univ (α:=Fin 3))]
  apply Finset.sum_le_sum
  intro d _
  apply (mul_le_mul_of_nonneg_left ((neg_le_neg (b (nb i d))).trans
    (halfLink (W q i) (W q (nb i d)))) (Transport.weightPos d)).trans_eq
  simp only [pairC,Complex.re_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp [nb,Complex.mul_re,Complex.mul_im]
  ring

theorem springFloor {q : Q} {B : ℝ} (h : ∀ j, level q j ≤ B) (i : CubicSite) :
    24*(density (q.chi i) - 748*B) ≤ 2*(pairC (q.chi i) (lap q.chi i)).re := by
  apply le_trans _ (areaGap _ _)
  rw [← Carrier.total,Finset.sum_mul]
  exact Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left
    (sub_le_sub_left (cap (h (nb i d))).1 _) (Transport.weightPos d)

theorem projected (x y z u v : C3) (a : ℝ)
    (h : ∀ k, (a:ℂ)*y k = -(361*z k)-361*x k-(2/361)*u k-2*v k) :
    a*density y = -361*(pairC y z).re - 361*(pairC y x).re -
      (2/361)*(pairC y u).re - 2*(pairC y v).re := by
  simp only [density,pairC,Complex.re_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have e := congrArg (fun b : ℂ => (star (y k)*b).re) (h k)
  simp [Complex.mul_re,Complex.mul_im,Complex.normSq_apply] at e ⊢
  linarith

theorem chiRow (x y : Q) (i : CubicSite) :
    (density (y.psi i) + w (density (y.chi i)) - 722)*density (y.chi i) =
    -361*(pairC (y.chi i) ((advance (1/19) x y).chi i)).re -
    361*(pairC (y.chi i) (x.chi i)).re -
    (2/361)*(pairC (W y i) (lap (W y) i)).re - 2*(pairC (y.chi i) (lap y.chi i)).re := by
  rw [show pairC (W y i) (lap (W y) i) =
      pairC (y.chi i) (fun k => -adj (y.psi i) (lap (W y) i) k) by
    simp [W,pairC,wedge,adj,Fin.sum_univ_succ]; ring]
  apply projected
  intro k
  rw [chiStep]
  ring

theorem psiRow (x y : Q) (i : CubicSite) :
    (density (y.chi i) + density (y.psi i) - 722)*density (y.psi i) =
    -361*(pairC (y.psi i) ((advance (1/19) x y).psi i)).re -
    361*(pairC (y.psi i) (x.psi i)).re -
    (2/361)*(pairC (W y i) (lap (W y) i)).re := by
  have e := projected (x.psi i) (y.psi i) ((advance (1/19) x y).psi i)
    (adj (y.chi i) (lap (W y) i)) 0 (density (y.chi i) + density (y.psi i) - 722) (by
      intro k
      rw [psiStep,Pi.zero_apply]
      push_cast
      ring)
  rw [areaPair,show pairC (y.psi i) 0 = 0 by simp [pairC]] at e
  simpa only [Complex.zero_re,mul_zero,sub_zero,W] using e

theorem well {B : ℝ} (b : 1 ≤ B) : 1530*B ≤ w (748*B) := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 387)
    (show 387 ≤ 748*B-19^2 by linarith) 4
  have g := mul_le_mul_of_nonneg_right h (show 0 ≤ 748*B-19^2 by linarith)
  unfold w
  rw [pow_succ (748*B-19^2) 4]
  linarith only [b,g]

/-- No interior maximum above the threshold. The next layer has to
overtake the current one if the preceding layer was no larger. -/
theorem accelerate {x y : Q} {i : CubicSite} {B : ℝ} (b : 1 ≤ B) (hit : level y i = B)
    (old : level x i ≤ B) (now : ∀ j, level y j ≤ B) :
    1.01*B < level (advance (1/19) x y) i := by
  by_contra! l
  have area := areaFloor now i
  have g : B ≤ B^2 := by nlinarith
  rcases (le_total (density (y.chi i)/748) (density (y.psi i)/1475)) with p | p
  · rw [level,max_eq_right p] at hit
    have d : density (y.psi i) = 1475*B := by linarith
    have a := psiRow x y i
    have f := pairLower (y.psi i) ((advance (1/19) x y).psi i)
    have e := pairLower (y.psi i) (x.psi i)
    rw [d] at a f e
    linarith only [a,f,e,area,(cap old).2,(cap l).2,g,
      mul_nonneg (nonneg (y.chi i)) (show 0 ≤ B by linarith),b]
  · rw [level,max_eq_left p] at hit
    have d : density (y.chi i) = 748*B := by linarith
    have a := chiRow x y i
    have f := pairLower (y.chi i) ((advance (1/19) x y).chi i)
    have e := pairLower (y.chi i) (x.chi i)
    have s := springFloor now i
    rw [d] at a f e s
    have bn : 0 ≤ B := by linarith
    linarith only [a,f,e,s,area,(cap old).1,(cap l).1,g,b,
      mul_nonneg (nonneg (y.psi i)) bn,mul_le_mul_of_nonneg_right (well b) bn]

theorem quiet (n : ℕ) (i : CubicSite) : level (history 0 n) i < 1 := by
  have a := gravityAxial 0 n i
  have h := (environment.self_of_nhds.1.radius n i).2
  have g := densityBox ((bathBox n).2 i)
  apply max_lt
  · simp [density,Fin.sum_univ_three,a.1,a.2.1,Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg ((history 0 n).chi i 2)]
  · linarith

variable {q : History} {A : Patch}

theorem peak (h : Dressed q (history 0) A) (m : ℕ) (i : CubicSite)
    (b : 1 ≤ level (q m) i) :
    ∃ j, level (q m) i ≤ level (q m) j ∧ ∀ k, level (q m) k ≤ level (q m) j := by
  obtain ⟨j,_,best⟩ := Finset.exists_max_image (insert i (reach A m)) (level (q m))
    ⟨i,Finset.mem_insert_self ..⟩
  have t := best i (Finset.mem_insert_self ..)
  refine ⟨j,t,?_⟩
  intro k
  by_cases g : k ∈ reach A m
  · exact best k (Finset.mem_insert_of_mem g)
  · have e := (footprint h.body h.background h.support m k g).1
    rw [level,e.1,e.2]
    exact (quiet m k).le.trans (b.trans t)

theorem escape (h : Dressed q (history 0) A) {m : ℕ} {B : ℝ}
    (b : 1 ≤ B) (prev : ∀ i, level (q m) i ≤ B) (start : ∃ i, B ≤ level (q (m+1)) i)
    (n : ℕ) : ∃ i, 1.01^n * B ≤ level (q (m+n+1)) i := by
  suffices ∃ i, 1.01^n * B ≤ level (q (m+n+1)) i ∧
      ∀ j, level (q (m+n)) j ≤ level (q (m+n+1)) i by
    obtain ⟨i,a,_⟩ := this
    exact ⟨i,a⟩
  induction n with
  | zero =>
    obtain ⟨i,g⟩ := start
    exact ⟨i,by simpa using g,fun j => (prev j).trans g⟩
  | succ n ih =>
    obtain ⟨i,g,u⟩ := ih
    have t : 1 ≤ 1.01^n * B := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num)) b
    obtain ⟨j,l,k⟩ := peak h _ i (t.trans g)
    have a := accelerate ((t.trans g).trans l) rfl ((u j).trans l) k
    rw [← forced h.body (m+n)] at a
    change ∃ z, 1.01^(n+1)*B ≤ level (q (m+n+2)) z ∧ ∀ u, level (q (m+n+1)) u ≤ level (q (m+n+2)) z
    refine ⟨j,?_,fun z => (k z).trans (by linarith [t.trans (g.trans l)])⟩
    rw [pow_succ]
    linarith only [g,l,a]

theorem top {f : CubicSite → C3} {i : CubicSite}
    (h : ∀ l, density (f l) ≤ density (f i)) : 0 ≤ (pairC (f i) (lap f i)).re := by
  have e := areaGap f i
  have a := (Finset.sum_nonneg (s:=Finset.univ) (fun d _ =>
    mul_nonneg (Transport.weightPos d) (sub_nonneg.mpr (h (nb i d))))).trans e
  linarith

variable (j : CubicSite) (a v : ℝ)

theorem chiSize (i : CubicSite) (h : i ∈ Release.pairSet j) :
    density ((runBody j a v 0 2).chi i) = a^2 + headroom^2 := by
  rw [atPair j a v i h]
  simp [density,Fin.sum_univ_three,Complex.normSq_eq_norm_sq,norm_pow,unitAlpha,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem power (i : CubicSite) (h : i ∈ Release.pairSet j) :
    let y := runBody j a v 0 2
    density (y.psi i) = 4*U*bath*(1+(driveAt j v i)^2) ∧
    density (W y i) = a^2 * density (y.psi i) := by
  intro y
  have p := (followPair (Release.pairSet j) (driveAt j v) a environment.self_of_nhds.1 i).1
  change y.psi i = _ at p
  rw [ite_eq_left h,offsetP,(bathMatter i 2).self_of_nhds,
    (bathMatter i 1).self_of_nhds,pow_one] at p
  have f := phasor i 0 (driveAt j v i) (by rw [turnZero,sinLaw]; linarith [rangeU.1])
  have m : y.psi i 2 = ↑(2*pitch i 0)*tuned i 0*(Complex.I + ↑(driveAt j v i)) *
      ↑(Real.sqrt (pop 0 i)) := by
    rw [p,← f]
    simp
    ring
  have c : y.chi i = _ := atPair j a v i h
  have t : Complex.normSq (tuned i 0) = 1 := by
    simp [Complex.normSq_apply,tuned,turnZero,pitchZero]
    nlinarith [Ssq,sinLaw]
  have pp : density (y.psi i) = Complex.normSq (y.psi i 2) := by
    rw [p]
    simp [density,Fin.sum_univ_three]
  constructor
  · have z (b : ℝ) : Complex.normSq (Complex.I + (b:ℂ)) = 1+b^2 := by
      simp [Complex.normSq_apply]; ring
    rw [pp,m]
    simp only [map_mul,t,z,Complex.normSq_ofReal,pitchZero,popZero]
    have d := Real.sq_sqrt background_interior.1.le
    ring_nf
    simp only [Ssq,d]
    ring
  · rw [pp]
    unfold W
    rw [c,p]
    simp [density,wedge,Fin.sum_univ_three,Complex.normSq_ofReal,pow_two]

theorem strong : 161 ≤ density ((runBody j a v 0 2).psi j) := by
  rw [(power j a v j (by simp [Release.pairSet])).1]
  have h : 161 ≤ 4*U*bath := by
    nlinarith only [mul_le_mul rangeU.1.le bathRange.1 (by norm_num) (by linarith [rangeU.1])]
  nlinarith only [h,mul_nonneg (by linarith : 0 ≤ 4*U*bath) (sq_nonneg (driveAt j v j))]

theorem peaks :
    let y := runBody j a v 0 2
    0 ≤ (pairC (W y j) (lap (W y) j)).re ∧
    0 ≤ (pairC (y.chi j) (lap y.chi j)).re := by
  intro y
  have inside : j ∈ Release.pairSet j := by simp [Release.pairSet]
  constructor
  · apply top
    intro i
    by_cases h : i ∈ Release.pairSet j
    · rw [(power j a v i h).2,(power j a v j inside).2,(power j a v i h).1,
        (power j a v j inside).1]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have u := rangeU.1
      have r := bathRange.1
      apply mul_le_mul_of_nonneg_left _ (by
        have uu : 0 < U := by linarith
        have bb : 0 < bath := by linarith
        positivity)
      by_cases g : i = j
      · rw [g]
      · simp [driveAt,g,sq_nonneg]
    · have z : W y i = 0 := noOuter _ _ _ environment.self_of_nhds.1 i h
      rw [z]
      simpa [density] using nonneg (W y j)
  · apply top
    intro i
    rw [chiSize j a v j inside]
    by_cases h : i ∈ Release.pairSet j
    · exact (chiSize j a v i h).le
    · have e : y.chi i = (history 0 2).chi i :=
        (offPair (Release.pairSet j) (driveAt j v) a environment.self_of_nhds.1 i h).2
      rw [e]
      have g := gravityAxial 0 2 i
      simp [density,Fin.sum_univ_three,g.1,g.2.1,Complex.normSq_eq_norm_sq]
      nlinarith [headLower,norm_nonneg ((history 0 2).chi i 2),
        (environment.self_of_nhds.1.radius 2 i).2]

theorem alignment :
    328 ≤ (pairC ((runBody j a v 0 2).chi j) ((runBody j a v 0 1).chi j)).re := by
  have e : (runBody j a v 0 1).chi j = (history 0 1).chi j := rfl
  have m := gravityAxial 0 1 j
  have t : (star LeanMetric.alpha)^2 * LeanMetric.alpha = star LeanMetric.alpha := by
    rw [pow_two,mul_assoc,show star LeanMetric.alpha * LeanMetric.alpha = 1 from
      LeanMetric.reference_rotors.1,mul_one]
  rw [e,atPair j a v j (by simp [Release.pairSet])]
  have k : pairC ![(a:ℂ),0,LeanMetric.alpha^2 * (headroom:ℂ)] ((history 0 1).chi j) =
      star LeanMetric.alpha * ↑headroom * ↑χref := by
    simp [pairC,Fin.sum_univ_three,m.1,m.2.1,clockMatch,axialC,rad,radius]
    simp only [Complex.star_def] at t
    linear_combination (headroom:ℂ)*(7565233/500000)*t
  rw [k]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.star_def,
    Complex.conj_re,mul_zero,sub_zero]
  linarith only [mul_le_mul MaxwellReuse.alphaBounds.1.le headLower (by norm_num) (by
    linarith [MaxwellReuse.alphaBounds.1])]

theorem firstWell {D : ℝ} (d : 699 ≤ D) : 778 ≤ w D := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 338)
    (show 338 ≤ D-19^2 by linarith) 5
  unfold w
  linarith only [h]

theorem crosses (high : 699 ≤ a^2 + headroom^2) :
    1 ≤ level (runBody j a v 0 3) j := by
  let r := runBody j a v 0
  have h : Dressed r (history 0) (Release.pairSet j) :=
    pairDressed _ _ _ environment.self_of_nhds.1
  have d : 699 ≤ density ((r 2).chi j) := by
    rw [chiSize j a v j (by simp [Release.pairSet])]
    exact high
  have e := chiRow (r 1) (r 2) j
  rw [← forced h.body 1] at e
  have g : 217 ≤ density ((r 2).psi j) + w (density ((r 2).chi j)) - 722 := by
    linarith only [firstWell d,strong j a v]
  have p := peaks j a v
  have b := pairLower ((r 2).chi j) ((r 3).chi j)
  apply le_trans _ (le_max_left _ _)
  change 1 ≤ density ((r 3).chi j) / 748
  have f := mul_le_mul_of_nonneg_right g (nonneg ((r 2).chi j))
  norm_num only [Nat.reduceAdd] at e
  unfold r at f d b e ⊢
  linarith only [f,d,b,p.1,p.2,alignment j a v,e]

theorem highAmplitude (h : 12 ≤ |a|) : 699 ≤ a^2 + headroom^2 := by
  have u := pow_le_pow_left₀ (by norm_num) h 2
  rw [sq_abs] at u
  nlinarith [headLower]

theorem firstHit (h : Dressed q (history 0) A)
    (init : ∀ i, level (q 1) i ≤ 1) (k : ℕ)
    (hit : ∃ i, 1 ≤ level (q (k+2)) i) (n : ℕ) :
    ∃ i, 1.01^n ≤ level (q (k+2+n)) i := by
  induction k generalizing n with
  | zero =>
    have g := escape h (m:=1) le_rfl init hit n
    simpa only [mul_one,show 1+n+1 = 0+2+n by omega] using g
  | succ k ih =>
    by_cases g : ∃ i, 1 ≤ level (q (k+2)) i
    · obtain ⟨i,l⟩ := ih g (n+1)
      rw [show k.succ+2+n = k+2+(n+1) by omega]
      exact ⟨i,(pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 1.01) (Nat.le_succ n)).trans l⟩
    · push Not at g
      have l := escape h (m:=k+2) le_rfl (fun i => (g i).le) hit n
      simpa only [mul_one,show k+2+n+1 = k.succ+2+n by omega] using l

theorem growth (high : 699 ≤ a^2 + headroom^2) (n : ℕ) :
    ∃ i, 1.01^n ≤ level (runBody j a v 0 (n+3)) i := by
  have h : Dressed (runBody j a v 0) (history 0) (Release.pairSet j) :=
    pairDressed _ _ _ environment.self_of_nhds.1
  rw [Nat.add_comm n 3]
  exact firstHit h (fun i => (quiet 1 i).le) 1 ⟨j,crosses j a v high⟩ n

theorem potential (p c : C3) (h : 915 ≤ density p) : density p ≤ Stage1.onsite p c := by
  have r : 0 ≤ V37Substrate.radialWell (density c) := by
    unfold V37Substrate.radialWell
    positivity
  unfold Stage1.onsite
  nlinarith only [h,r,mul_nonneg (nonneg c) (nonneg p),
    mul_nonneg (nonneg p) (show 0 ≤ density p-915 by linarith)]

theorem total (x y : Q) (i : CubicSite) :
    Stage1.onsite (x.psi i) (x.chi i) ≤ Stage2.nativeEnergy x y i := by
  unfold Stage2.nativeEnergy
  apply le_add_of_le_of_nonneg
  · exact le_add_of_nonneg_left (div_nonneg (add_nonneg (nonneg _) (nonneg _)) (by norm_num))
  · apply Finset.sum_nonneg
    intro d _
    unfold Stage1.bond
    have p := Transport.weightPos d
    exact add_nonneg (mul_nonneg (div_nonneg p (by positivity)) (nonneg _))
      (mul_nonneg (div_nonneg p (by norm_num)) (nonneg _))

theorem expensive {x : Q} {i : CubicSite} {B : ℝ} (h : max B 915 < level x i) :
    B < Stage1.onsite (x.psi i) (x.chi i) := by
  rcases lt_max_iff.mp h with t|t
  · rw [max_lt_iff] at t
    exact lt_of_lt_of_le (by linarith) (onSiteFloor _ _ (by linarith))
  · rw [max_lt_iff] at t
    exact lt_of_lt_of_le (by linarith) (potential _ _ (by linarith))

/-- A single excursion on the free control forbids even a uniform local
potential bound. The site witnessing failure may change with the layer. -/
theorem noExcursion (h : Dressed q (history 0) A) (init : ∀ i, level (q 1) i ≤ 1)
    {B : ℝ} (uniform : ∀ n i, Stage1.onsite ((q (n+2)).psi i) ((q (n+2)).chi i) ≤ B)
    (k : ℕ) (j : CubicSite) : level (q (k+2)) j < 1 := by
  by_contra! t
  obtain ⟨n,r⟩ := pow_unbounded_of_one_lt (max B 915) (by norm_num : (1:ℝ) < 1.01)
  obtain ⟨i,u⟩ := firstHit h init k ⟨j,t⟩ n
  rw [show k+2+n=k+n+2 by omega] at u
  exact (not_lt_of_ge (uniform _ i)) (expensive (r.trans_le u))

def burst (B : ℝ) (x y : Q) : Prop :=
  ∃ i, B < Stage1.onsite (x.psi i) (x.chi i) ∧ B < Stage2.nativeEnergy x y i

theorem event (x y : Q) (i : CubicSite) (B : ℝ) (h : max B 915 < level x i) :
    burst B x y :=
  ⟨i,expensive h,(expensive h).trans_le (total x y i)⟩

attribute [local irreducible] runBody

theorem failure (site : ℕ → CubicSite) (amp push : ℕ → ℝ)
    (high : ∀ᶠ n in atTop, 699 ≤ (amp n)^2 + headroom^2)
    (time : ℕ → ℕ) (long : Tendsto time atTop atTop) (B : ℝ) :
    ∀ᶠ n in atTop, burst B
      (runBody (site n) (amp n) (push n) 0 (time n+3))
      (runBody (site n) (amp n) (push n) 0 (time n+4)) := by
  have l := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 1.01)).comp long
  filter_upwards [l.eventually (eventually_gt_atTop (max B 915)),high] with n e g
  obtain ⟨i,t⟩ := growth (site n) (amp n) (push n) g (time n)
  change max B 915 < (1.01:ℝ)^time n at e
  exact event (runBody (site n) (amp n) (push n) 0 (time n+3))
    (runBody (site n) (amp n) (push n) 0 (time n+4)) i B (e.trans_le t)

theorem safe {x : Q} {i : CubicSite} (h : level x i < 1) :
    Stage1.onsite (x.psi i) (x.chi i) ≤ 1145008 := by
  obtain ⟨a,b⟩ := cap h.le
  have d : |density (x.chi i) - 19^2| ≤ 387 := by
    rw [abs_le]
    constructor <;> linarith [nonneg (x.chi i)]
  have u := pow_le_pow_left₀ (abs_nonneg _) d 6
  rw [Even.pow_abs (show Even 6 from ⟨3,rfl⟩)] at u
  have g := mul_le_mul a b (nonneg _) (by norm_num)
  have t := pow_le_pow_left₀ (nonneg _) b 2
  unfold Stage1.onsite V37Substrate.radialWell V37Substrate.chi0
  linarith only [u,g,t]

/-- This is a criterion for the entire free disturbance. It does not
identify which site belongs to a moving core. -/
theorem boundedIff (h : Dressed q (history 0) A) (init : ∀ i, level (q 1) i ≤ 1) :
    (∃ B : ℝ, ∀ n i, Stage1.onsite ((q (n+2)).psi i) ((q (n+2)).chi i) ≤ B) ↔
    ∀ n i, level (q (n+2)) i < 1 := by
  constructor
  · rintro ⟨_,u⟩
    exact noExcursion h init u
  · exact fun z => ⟨1145008,fun n i => safe (z n i)⟩


end LightDeflection.Escape
