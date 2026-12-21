import LightDeflection.PulseTail
import LightDeflection.TipDominance
import LightDeflection.CoreOnset
noncomputable section
namespace LightDeflection.PulseFront
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.Joint
open LightDeflection.PulseTail (tandemShot brightness)
set_option maxHeartbeats 520000

def tip (j : CubicSite) (N : ℕ) : ℤ := depth j + 2 * (N:ℤ)

def power (j : CubicSite) (N : ℕ) (s : ℝ) (i : CubicSite) :=
  Complex.normSq (launchField j s (N+1) i)

def reading (j : CubicSite) (N : ℕ) (s : ℝ) (t : ℤ) (w : Flyby.Bond) :=
  Carrier.net (setup j) s N t w

def screen (j : CubicSite) (N : ℕ) := reach (tandem j) (N+1)

def lastPlane (j : CubicSite) (N : ℕ) (t : ℤ) (w : Flyby.Bond) (p : CubicSite → ℝ) :=
  Flyby.plane (screen j N) t w (fun i d => c19Weight d * (p (nb i d) / 4))

theorem outside (j i : CubicSite) (N : ℕ) (s : ℝ)
    (h : tip j N < |lateral i - lateral j| + depth i) :
    ∀ n ≤ N, launchField j s n i = 0 ∧ launchField j s (n+1) i = 0 := by
  have no : i ∉ reach (tandem j) N := fun g => h.not_ge (narrow j g)
  exact Carrier.silent (setup j) s (N:=N) no

/-- Ahead of the last active layer the full recorded carrier transfer is
exactly the energy assigned to the crossing bond at the end of the window. -/
theorem boundaryOnly (j i : CubicSite) (n : ℕ) (s : ℝ)
    (h : tip j (n+1) < depth i) (d : C19Neighbor) :
    Carrier.across (setup j) s (n+1) i d =
      c19Weight d * (power j (n+1) s (nb i d) / 4) := by
  have a := outside j i (n+1) s (by have := abs_nonneg (lateral i - lateral j); omega)
  have b := outside j (nb i d) n s (by
    have := abs_nonneg (lateral (nb i d) - lateral j)
    have hd := (Dynamic.bounds d).1
    unfold tip at *
    rw [stepDepth]
    omega)
  have z (k : ℕ) (hk : k < n) : Carrier.flow (lit (setup j) s) k i d = 0 := by
    change c19Weight d * Carrier.flux (launchField j s k i) (launchField j s (k+1) i)
      (launchField j s (k+2) i) (launchField j s k (nb i d))
      (launchField j s (k+1) (nb i d)) (launchField j s (k+2) (nb i d)) = _
    simp [(a k (by omega)).1,(a k (by omega)).2,(a (k+1) (by omega)).2,
      (b k (by omega)).1,(b k (by omega)).2,(b (k+1) (by omega)).2,Carrier.flux,dotR]
  rw [Carrier.across,Finset.sum_range_succ,Finset.sum_eq_zero (fun k hk => z k (Finset.mem_range.mp hk)),
    zero_add]
  change c19Weight d * Carrier.flux (launchField j s n i) (launchField j s (n+1) i)
    (launchField j s (n+2) i) (launchField j s n (nb i d)) (launchField j s (n+1) (nb i d))
    (launchField j s (n+2) (nb i d)) = _
  simp [power,(a n (by omega)).1,(a n (by omega)).2,(a (n+1) le_rfl).2,
    (b n le_rfl).1,(b n le_rfl).2,Carrier.flux,dotR]

theorem atFront (j : CubicSite) (n : ℕ) (s : ℝ) (t : ℤ) (h : tip j (n+1) < t) (w : Flyby.Bond) :
    reading j (n+1) s t w = lastPlane j (n+1) t w (power j (n+1) s) := by
  change Flyby.plane (screen j (n+1)) t w (Carrier.across (setup j) s (n+1)) = _
  unfold lastPlane Flyby.plane
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro d _
  split
  · next e => rw [boundaryOnly j i n s (lt_of_lt_of_le h e.1)]
  · rfl

def detector (j : CubicSite) : Receiver.Shot :=
  ⟨exampleLaunch,Real.pi/3,tandem j,j,by simp [tandem]⟩

theorem forward (j : CubicSite) (n : ℕ) (t : ℤ)
    (h : tip j (n+1) < t) (h' : t ≤ tip j (n+1) + 2) :
    0 < reading j (n+1) 0 t mass := by
  let l := (detector j).station (n+1)
  have positive : 0 < power j (n+1) 0 l := Receiver.frontNonzero (detector j) (n+1)
  have dl : depth l = tip j (n+1) := (detector j).rangeLaw (n+1)
  have mem : l ∈ reach (tandem j) (n+1) := by
    by_contra off
    have z : launchField j 0 (n+1+1) l = 0 :=
      (Carrier.silent (setup j) 0 (N:=n+1) off (n+1) le_rfl).2
    simp [power,z] at positive
  have r : lead l ∈ screen j (n+1) :=
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨l,mem,Finset.mem_image.mpr ⟨17,Finset.mem_univ _,rfl⟩⟩)
  have rev : nb (lead l) 14 = l := reverseSite l 17
  rw [atFront j n 0 t h]
  unfold lastPlane Flyby.plane
  have z (i : CubicSite) (d : C19Neighbor) :
      0 ≤ if t ≤ depth i ∧ depth (nb i d) < t then
        mass i d * (c19Weight d * (power j (n+1) 0 (nb i d) / 4)) else 0 := by
    split
    · rw [mass,one_mul]
      exact mul_nonneg (wPos d).le (div_nonneg (Complex.normSq_nonneg _) (by norm_num))
    · exact le_rfl
  apply Finset.sum_pos' (fun i _ => Finset.sum_nonneg (fun d _ => z i d))
  refine ⟨lead l,r,Finset.sum_pos' (fun d _ => z _ d) ⟨14,Finset.mem_univ _,?_⟩⟩
  rw [ite_eq_left (by rw [rev,leadDepth,dl]; exact ⟨h',h⟩),mass,one_mul,rev]
  exact mul_pos (wPos _) (div_pos positive (by norm_num))

theorem centerTip (j : CubicSite) (n : ℕ) (s : ℝ) :
    centerAt (tandemShot j (n+1)) (tip j (n+1) + 2) s = 0 := by
  let N := n+1
  change reading j (n+1) s (tip j (n+1)+2) (Flyby.offset (lateral j)) / _ = 0
  rw [atFront _ _ _ _ (by omega)]
  suffices lastPlane j (n+1) (tip j (n+1)+2) (Flyby.offset (lateral j)) (power j (n+1) s) = 0 by
    rw [this,zero_div]
  unfold lastPlane Flyby.plane
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro d _
  split
  · next h =>
    have a : tip j N ≤ depth (nb i d) := by
      rw [stepDepth]
      have := (Dynamic.bounds d).1
      unfold N; omega
    by_cases b : tip j N < |lateral (nb i d) - lateral j| + depth (nb i d)
    · have z := (outside j _ N s b N le_rfl).2
      change _ * (_ * (power j N s _ / 4)) = _
      simp [power,z]
    · have e : lateral (nb i d) = lateral j := by
        have v : |lateral (nb i d) - lateral j| ≤ 0 := by omega
        exact sub_eq_zero.mp (abs_nonpos_iff.mp v)
      have d14 : d = 14 := by
        by_contra ne
        have k := (Dynamic.bounds d).2.2 ne
        rw [stepDepth] at b
        unfold N at b
        have := abs_nonneg (lateral (nb i d) - lateral j)
        omega
      have f : lateral i = lateral j := by
        rwa [lateralStep,d14,show skew 14 = 0 by rfl,add_zero] at e
      simp [Flyby.offset,arm,e,f]
  · rfl

def gap (j : CubicSite) (N : ℕ) := brightness (tandemShot j N) (N+1)

theorem gapRate (j : CubicSite) (N : ℕ) (i : CubicSite) :
    HasDerivAt (fun s => power j N s i - power j N s (mirror (lateral j) i)) (gap j N i) 0 :=
  PulseTail.contrast (tandemShot j N) (N+1) i

theorem gapFlip (j : CubicSite) (N : ℕ) (i : CubicSite) :
    gap j N (mirror (lateral j) i) = -gap j N i := by
  have a := gapRate j N (mirror (lateral j) i)
  simp only [twice] at a
  have h := (gapRate j N i).neg
  rw [show -(fun s => power j N s i - power j N s (mirror (lateral j) i)) =
      fun s => power j N s (mirror (lateral j) i) - power j N s i by funext s; simp] at h
  exact a.unique h

theorem reflect (j : CubicSite) (N : ℕ) (t : ℤ) (p : CubicSite → ℝ) :
    lastPlane j N t (Flyby.offset (lateral j)) (fun i => p (mirror (lateral j) i)) =
      -lastPlane j N t (Flyby.offset (lateral j)) p := by
  have sym : Dynamic.reflected (lateral j) (screen j N) = screen j N :=
    OpticalReflection.screenSym (tandemShot j N)
  unfold lastPlane
  conv_rhs => arg 1; arg 1; rw [← sym]
  rw [Flyby.plane,Flyby.plane,Dynamic.reflected,
    Finset.sum_image (Function.Involutive.injective (twice _)).injOn,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_neg_distrib]
  apply Fintype.sum_equiv flipDir
  intro d
  rw [← mirroredNeighbor,sameDepth,sameDepth,Flyby.offset,Flyby.offset,← mirroredNeighbor,armFlip,armFlip]
  simp only [keepWeight]
  split <;> ring

theorem paired (j : CubicSite) (N : ℕ) (t : ℤ) (p : CubicSite → ℝ) :
    lastPlane j N t (Flyby.offset (lateral j)) (fun i => p i - p (mirror (lateral j) i)) / 2 =
      lastPlane j N t (Flyby.offset (lateral j)) p := by
  have e : lastPlane j N t (Flyby.offset (lateral j)) (fun i => p i - p (mirror (lateral j) i)) =
      lastPlane j N t (Flyby.offset (lateral j)) p -
      lastPlane j N t (Flyby.offset (lateral j)) (fun i => p (mirror (lateral j) i)) := by
    simp only [lastPlane,Flyby.plane,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro d _
    split <;> ring
  rw [e,reflect]
  ring

theorem signedMoment (j : CubicSite) (n : ℕ) (t : ℤ) (h : tip j (n+1) < t) :
    HasDerivAt (fun s => reading j (n+1) s t (Flyby.offset (lateral j)))
      (lastPlane j (n+1) t (Flyby.offset (lateral j)) (gap j (n+1)) / 2) 0 := by
  have e : (fun s => reading j (n+1) s t (Flyby.offset (lateral j))) = fun s =>
      lastPlane j (n+1) t (Flyby.offset (lateral j))
        (fun i => power j (n+1) s i - power j (n+1) s (mirror (lateral j) i)) / 2 := by
    funext s
    rw [paired,atFront _ _ _ _ h]
  rw [e]
  apply HasDerivAt.div_const
  unfold lastPlane Flyby.plane
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro d _
  by_cases k : t ≤ depth i ∧ depth (nb i d) < t
  · simp only [k]
    exact (((gapRate j (n+1) (nb i d)).div_const 4).const_mul _).const_mul _
  · simp only [k,ite_false]; exact hasDerivAt_const _ _

theorem gapNonneg {j l : CubicSite} (hj : 0 < lateral j)
    (h : depth j + 2 ≤ depth l) (hl : lateral l < lateral j) :
    0 ≤ gap j 2 l := by
  have mr : lateral (mirror (lateral j) l) > lateral j := by
    simp [lateral,mirror] at hl ⊢; omega
  have a := powerDifferential j l h hl.ne
  have b := powerDifferential j (mirror (lateral j) l) (by rwa [sameDepth]) mr.ne'
  rw [← (gapRate j 2 l).deriv]
  change 0 ≤ deriv (fun s => Complex.normSq (launchField j s 3 l) -
    Complex.normSq (launchField j s 3 (mirror (lateral j) l))) 0
  rw [(a.fun_sub b).deriv]
  exact sub_nonneg.mpr (powerWeak hj h hl)

theorem eachCrossing (j i : CubicSite) (hj : 0 < lateral j) (d : C19Neighbor)
    (h : depth j + 5 ≤ depth i ∧ depth (nb i d) < depth j + 5) :
    Flyby.offset (lateral j) i d * (c19Weight d * (gap j 2 (nb i d) / 4)) ≤ 0 := by
  have z := h.2
  rw [stepDepth,← rise] at z
  have hp : -2 ≤ rise d := (Dynamic.bounds d).1
  have r : -1 ≤ skew d ∧ skew d ≤ 1 :=
    (show ∀ v, rise v < 0 → -1 ≤ skew v ∧ skew v ≤ 1 by decide) d (by omega)
  have dep : depth j + 2 ≤ depth (nb i d) := by rw [stepDepth,← rise]; omega
  have v := lateralStep i d
  have w := wPos d
  rcases lt_trichotomy (lateral (nb i d)) (lateral j) with m|m|m
  · have f : lateral i ≤ lateral j := by omega
    have a : Flyby.offset (lateral j) i d ≤ 0 := by
      unfold Flyby.offset arm
      have a : (lateral i:ℝ) ≤ lateral j := by exact_mod_cast f
      have b : (lateral (nb i d):ℝ) < lateral j := by exact_mod_cast m
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg a
      (mul_nonneg w.le (div_nonneg (gapNonneg hj dep m) (by norm_num)))
  · have a := gapFlip j 2 (nb i d)
    rw [fixedMirror m] at a
    rw [show gap j 2 (nb i d) = 0 by linarith only [a]]
    simp
  · have f : lateral j ≤ lateral i := by omega
    have a : 0 ≤ Flyby.offset (lateral j) i d := by
      unfold Flyby.offset arm
      have a : (lateral j:ℝ) ≤ lateral i := by exact_mod_cast f
      have b : (lateral j:ℝ) < lateral (nb i d) := by exact_mod_cast m
      linarith
    have lt : lateral (mirror (lateral j) (nb i d)) < lateral j := by
      simp [lateral,mirror] at m ⊢; omega
    have neg := gapNonneg hj (by rwa [sameDepth]) lt
    rw [gapFlip] at neg
    exact mul_nonpos_of_nonneg_of_nonpos a
      (mul_nonpos_of_nonneg_of_nonpos w.le (div_nonpos_of_nonpos_of_nonneg
        (neg_nonneg.mp neg) (by norm_num)))

private theorem enter {j i : CubicSite} {N : ℕ} (hi : i ∈ reach (tandem j) N)
    (d : C19Neighbor) : nb i d ∈ reach (tandem j) (N+1) :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨i,hi,Finset.mem_image.mpr ⟨d,Finset.mem_univ _,rfl⟩⟩)

private theorem gapTwo (j l : CubicSite) :
    gap j 2 l = brightness (tandemShot j 2) 3 l := by
  unfold gap
  exact congrArg (fun k => brightness (tandemShot j 2) k l) (show (2:ℕ)+1 = 3 from rfl)

attribute [local irreducible] brightness
private theorem strictNear (j : CubicSite) (hj : 0 < lateral j) :
    0 < gap j 2 (innerHit j) := by
  rw [gapTwo]
  exact PulseTail.earlyPositive j hj 2

attribute [local irreducible] gap
set_option maxHeartbeats 1250000 in
theorem strictPlane (j : CubicSite) (hj : 0 < lateral j) :
    lastPlane j 2 (depth j + 5) (Flyby.offset (lateral j)) (gap j 2) < 0 := by
  let i := lead (innerHit j)
  have m : i ∈ screen j 2 :=
    enter (enter (enter (j:=j) (i:=j) (N:=0) (by simp [reach,tandem]) 17) (flipDir 2)) 17
  have back : nb i 14 = innerHit j := reverseSite (innerHit j) 17
  have g : 0 < gap j 2 (innerHit j) := strictNear j hj
  obtain ⟨p,q⟩ := innerHitPos j
  have cross : depth j + 5 ≤ depth i ∧ depth (nb i 14) < depth j + 5 := by
    rw [back,show depth i = depth (innerHit j)+2 from leadDepth _]; omega
  have off : Flyby.offset (lateral j) i 14 = -1 := by
    unfold Flyby.offset arm
    rw [back,show lateral i = lateral (innerHit j) from leadSide _,q]
    push_cast; ring
  have all (l : CubicSite) (d : C19Neighbor) :
      (if depth j + 5 ≤ depth l ∧ depth (nb l d) < depth j + 5 then
        Flyby.offset (lateral j) l d * (c19Weight d * (gap j 2 (nb l d) / 4)) else 0) ≤ 0 := by
    split
    · next h => exact eachCrossing j l hj d h
    · exact le_rfl
  unfold lastPlane Flyby.plane
  apply Finset.sum_neg'
  · exact fun l _ => Finset.sum_nonpos (fun d _ => all l d)
  refine ⟨i,m,?_⟩
  apply Finset.sum_neg'
  · exact fun d _ => all i d
  refine ⟨14,Finset.mem_univ _,?_⟩
  rw [ite_eq_left cross,off,neg_one_mul]
  dsimp only
  rw [back]
  exact neg_neg_of_pos (mul_pos (wPos _) (div_pos g (by norm_num)))

def edgeSpan (j : CubicSite) (n : ℕ) : Span (tandemShot j (n+1)) where
  lo := tip j (n+1) + 1
  hi := tip j (n+1) + 2
  ordered := by omega
  enter := forward j n _ (by omega) (by omega)
  leave := forward j n _ (by omega) le_rfl

theorem firstRate (j : CubicSite) (hj : 0 < lateral j) (ω : ℝ) :
    Joint.planeRate (tandemShot j 2) ω (depth j + 5) < 0 := by
  have a : tip j (1+1) < depth j + 5 := by norm_num [tip]
  have b : depth j + 5 ≤ tip j (1+1) + 2 := by norm_num [tip]; omega
  have f := forward j 1 _ a b
  have q := signedMoment j 1 _ a
  have eq : (fun s => Flyby.plane (reach (setup j).A (2+1)) (depth j+5) (Flyby.offset (lateral j))
      (linkRecord ω (lit (setup j) s) 2)) =
      (fun s => reading j (1+1) s (depth j+5) (Flyby.offset (lateral j))) :=
    funext fun s => (Joint.planeEq ω _ _ _ _ _).symm
  unfold Joint.planeRate
  simp only [tandemShot]
  rw [eq,q.deriv]
  exact div_neg_of_neg_of_pos (div_neg_of_neg_of_pos (strictPlane j hj) (by norm_num)) f

theorem outerRate (j : CubicSite) (n : ℕ) (ω : ℝ) :
    Joint.planeRate (tandemShot j (n+1)) ω (tip j (n+1) + 2) = 0 := by
  have v := centerSlope (tandemShot j (n+1)) ω _ (edgeSpan j n).leave
  change HasDerivAt (centerAt (tandemShot j (n+1)) (tip j (n+1)+2)) _ 0 at v
  rw [show centerAt (tandemShot j (n+1)) (tip j (n+1)+2) = fun _ : ℝ => (0:ℝ) from
    funext (centerTip j n)] at v
  exact v.unique (hasDerivAt_const _ _)

theorem outwardRate (j : CubicSite) (hj : 0 < lateral j) (ω : ℝ) :
    0 < Joint.slopeAt (tandemShot j (1+1)) ω (edgeSpan j 1) := by
  have a : (edgeSpan j 1).lo = depth j + 5 := by
    change tip j (1+1) + 1 = _
    norm_num [tip]; omega
  have sep : 0 < Flyby.separation (edgeSpan j 1).lo (edgeSpan j 1).hi :=
    sub_pos.mpr (by exact_mod_cast (edgeSpan j 1).ordered)
  unfold Joint.slopeAt
  apply div_pos _ sep
  rw [show (edgeSpan j 1).hi = tip j (1+1) + 2 from rfl,outerRate,a,zero_sub]
  exact neg_pos.mpr (firstRate j hj ω)

/-- Both denominators remain positive for sufficiently weak positive source.
The center on the near plane moves inward, while the secant points outward. -/
theorem twoPlanes (j : CubicSite) (hj : 0 < lateral j) :
    ∀ᶠ s : ℝ in 𝓝[>] 0,
      0 < reading j 2 s (depth j + 5) mass ∧
      0 < reading j 2 s (depth j + 6) mass ∧
      centerAt (tandemShot j 2) (depth j + 5) s < 0 ∧
      centerAt (tandemShot j 2) (depth j + 6) s = 0 ∧
      0 < directionAt (tandemShot j (1+1)) (edgeSpan j 1) s := by
  have a : (edgeSpan j 1).lo = depth j + 5 := by
    change tip j (1+1) + 1 = _
    norm_num [tip]; omega
  have b : (edgeSpan j 1).hi = depth j + 6 := by
    change tip j (1+1) + 2 = _
    norm_num [tip]; omega
  have lo : 0 < Carrier.net (setup j) 0 2 (depth j+5) mass := by
    rw [← a]; exact (edgeSpan j 1).enter
  have hi : 0 < Carrier.net (setup j) 0 2 (depth j+6) mass := by
    rw [← b]; exact (edgeSpan j 1).leave
  have v := centerSlope (tandemShot j 2) 0 (depth j + 5) lo
  have fall := CoreOnset.falls v.differentiableAt (centerZero _ _) (by rw [v.deriv]; exact firstRate j hj 0)
  have pos (t : ℤ) (h : 0 < Carrier.net (setup j) 0 2 t mass) :
      ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < reading j 2 s t mass :=
    ((Carrier.smoothNet (setup j) 2 t mass).continuousAt.eventually (lt_mem_nhds h)).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [pos _ lo,pos _ hi,fall] with s l r g
  have z : centerAt (tandemShot j 2) (depth j + 6) s = 0 := by
    rw [← b]; exact centerTip j 1 s
  refine ⟨l,r,g,z,?_⟩
  unfold directionAt
  rw [a,b]
  apply Real.arctan_pos.mpr
  exact div_pos (sub_pos.mpr (g.trans_eq z.symm))
    (sub_pos.mpr (by exact_mod_cast (show depth j + 5 < depth j + 6 by omega)))

/-- If the cutoff precedes arrival at a plane, both orientations of the
interior sum vanish even in a much longer final record. -/
private theorem noOdd (j : CubicSite) (N K k : ℕ) (hk : k < K)
    (i : CubicSite) (h : tip j K < depth i) :
    PulseTail.delta (tandemShot j N) (k+1) i = 0 := by
  have zero (l : CubicSite) (hl : tip j K < depth l) :
      twiceSummed (OpticalReflection.sensitivity (setup j)) (k+1) l = 0 := by
    have d := OpticalReflection.response (setup j) (k+1) l
    have q : (fun s => OpticalReflection.wave (setup j) s (k+1) l) = fun _ : ℝ => (0:ℂ) := by
      funext s
      exact (outside j l K s (by have := abs_nonneg (lateral l - lateral j); omega) k hk.le).2
    rw [q] at d
    exact d.unique (hasDerivAt_const _ _)
  rw [PulseTail.oddResponse]
  simp only [tandemShot,oddPart,zero i h,zero (mirror (lateral j) i) (by rwa [sameDepth]),
    sub_self,zero_div]

theorem beforeArrival (j : CubicSite) (N K : ℕ) (t : ℤ) (ht : tip j K < t) :
    PulseTail.plane (tandemShot j N) K t = 0 := by
  let x := tandemShot j N
  unfold PulseTail.plane
  apply div_eq_zero_iff.mpr
  left
  unfold Flyby.plane
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro d _
  split
  · next e =>
    have deep := ht.trans_le e.1
    have f : PulseTail.kept x K i (nb i d) = 0 := by
      unfold PulseTail.kept PulseTail.early
      apply Finset.sum_eq_zero
      intro k _
      split
      · next hk =>
        have z : Accumulated.travel (Accumulated.trace (PulseTail.force x) i) (k+1) = 0 :=
          noOdd j N K k hk i deep
        simp [PulseTail.passage,z,dotR]
      · rfl
    have b : PulseTail.kept x K (nb i d) i = 0 := by
      unfold PulseTail.kept PulseTail.early
      apply Finset.sum_eq_zero
      intro k _
      split
      · next hk =>
        have z := outside j i K 0 (by have := abs_nonneg (lateral i - lateral j); omega)
        have a : PulseTail.control x k i = 0 := (z k hk.le).1
        have c : PulseTail.control x (k+2) i = 0 := (z (k+1) hk).2
        simp [PulseTail.passage,PulseTail.swing,Accumulated.trace,a,c,dotR]
      · rfl
    change _ * PulseTail.partialBond x K i d = 0
    rw [PulseTail.partialBond,f,b,sub_self,zero_div,mul_zero,mul_zero]
  · rfl

theorem lateOnly (j : CubicSite) (n K : ℕ) :
    PulseTail.segment (edgeSpan j n) K = 0 := by
  have a : PulseTail.segment (edgeSpan j n) K = PulseTail.segment (edgeSpan j n) (min K (n+1)) := by
    have b (i l : CubicSite) :
        PulseTail.kept (tandemShot j (n+1)) K i l =
          PulseTail.kept (tandemShot j (n+1)) (min K (n+1)) i l := by
      unfold PulseTail.kept PulseTail.early
      apply Finset.sum_congr rfl
      intro k hk
      have v : k < n+1 := Finset.mem_range.mp hk
      simp only [lt_min_iff,v,and_true]
    have q : PulseTail.partialBond (tandemShot j (n+1)) K =
        PulseTail.partialBond (tandemShot j (n+1)) (min K (n+1)) := by
      funext i d
      unfold PulseTail.partialBond
      rw [b i (nb i d),b (nb i d) i]
    simp only [PulseTail.segment,PulseTail.plane,q]
  have h : tip j (min K (n+1)) ≤ tip j (n+1) := by unfold tip; omega
  rw [a,PulseTail.segment,beforeArrival j _ _ _ (show tip j (min K (n+1)) < (edgeSpan j n).hi by
      change tip j (min K (n+1)) < tip j (n+1)+2; omega),
    beforeArrival j _ _ _ (show tip j (min K (n+1)) < (edgeSpan j n).lo by
      change tip j (min K (n+1)) < tip j (n+1)+1; omega),sub_self,zero_div]

/-- A fixed early window cannot give a positive four-plane margin once
even the first plane is beyond its reach. No restriction on final duration. -/
theorem noEarlyMargin (a : Sample) {j : CubicSite} {N K : ℕ}
    (run : a.x = tandemShot j N) (h : tip j K < a.incoming.lo) :
    PulseTail.prefixTurn a K = 0 ∧
    Accumulated.light a ^ 2 ≤ PulseTail.price a K := by
  have clear (t : ℤ) (ht : tip j K < t) : PulseTail.plane a.x K t = 0 := by
    rw [run]
    exact beforeArrival j N K t ht
  have far : tip j K < a.outgoing.lo :=
    h.trans (a.incoming.ordered.trans (a.upstream.trans a.downstream))
  have e : PulseTail.prefixTurn a K = 0 := by
    unfold PulseTail.prefixTurn PulseTail.segment
    rw [clear _ (h.trans a.incoming.ordered),clear _ h,
        clear _ (far.trans a.outgoing.ordered),clear _ far]
    simp
  exact ⟨e,by simpa only [e,sub_zero] using PulseTail.protection a K⟩

theorem cutoffMustGrow (a : Sample) {j : CubicSite} {N K : ℕ}
    (run : a.x = tandemShot j N) (h : PulseTail.prefixTurn a K ≠ 0) :
    a.incoming.lo - depth j ≤ 2 * (K:ℤ) := by
  by_contra! bad
  exact h (noEarlyMargin a (K:=K) run (by unfold tip; omega)).1

end LightDeflection.PulseFront
