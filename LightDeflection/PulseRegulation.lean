import LightDeflection.PulseSlice
import LightDeflection.CoreSplit
noncomputable section
namespace LightDeflection.PulseRegulation
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.PulseWake (control odd)
open LightDeflection.PulseSlice (layer old prior)
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 900000

theorem planar (j : CubicSite) (s : ℝ) (n : ℕ) :
    CoreSplit.plane (lit (setup j) s n) := by
  have init (k : ℕ) : CoreSplit.plane
      (Dynamic.join (depth j) (prepared exampleLaunch (Real.pi/3) (tandem j) k) (Stage2.history s k)) := by
    intro i
    obtain ⟨_,a,_,b⟩ := gravityAxial s k i
    by_cases h : depth i ≤ depth j
    · simp only [Dynamic.join,h,ite_true,prepared]
      by_cases e : i ∈ tandem j <;>
        simp [e,beam,Wave.history,Wave.carrier,Wave.profile,Wave.tangent,mode,Dynamic.vacuum]
      rfl
    · simp [Dynamic.join,h,a,b]
  have f : Stage1.FreelyEvolves Wave.tick (lit (setup j) s) := launched _ _ _ _ _
  induction n using Nat.twoStepInduction with
  | zero => exact init 0
  | one => exact init 1
  | more n a b => rw [forced f n]; exact CoreSplit.planar a b

theorem shapeBound (j i : CubicSite) (h : depth j+3 ≤ depth i) :
    PulseWake.shape j i ≤ 1152 := by
  have z (l : CubicSite) : rayWeight j l ≤ 24 := by
    rw [rayWeight,← Carrier.total]
    apply Finset.sum_le_sum
    intro d _
    split
    · exact le_rfl
    · exact (wPos d).le
  have small : PulseSlice.factor ≤ 2 := by
    unfold PulseSlice.factor
    linarith only [Stability.bathRange.2]
  calc
    _ ≤ ∑ d : C19Neighbor, c19Weight d * 24 * 2 := by
      apply Finset.sum_le_sum
      intro d _
      rw [PulseSlice.path j i h d]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (z _) (wPos d).le) small
        (by unfold PulseSlice.factor; linarith [Stability.bathRange.1])
        (mul_nonneg (wPos d).le (by norm_num))
    _ = _ := by rw [← Finset.sum_mul,← Finset.sum_mul,Carrier.total]; norm_num

theorem small (j i : CubicSite) (h : depth j+3 ≤ depth i) :
    ‖(control j 3).chi i 0‖ ≤ 1/20 := by
  have v : ‖tipAmp j‖ ≤ 1 := by
    have e : Complex.normSq (tipAmp j) = 1^2 := (launchData exampleLaunch (Real.pi/3) j).1
    rw [Complex.normSq_eq_norm_sq] at e
    exact le_of_sq_le_sq e.le (by norm_num)
  change ‖launchField j 0 3 i‖ ≤ _
  rw [PulseWake.aligned h,launchGain,norm_mul,norm_mul,norm_mul,gainNorm,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (PulseWake.positiveShape _ _)]
  linarith only [mul_le_mul (shapeBound j i h) v (norm_nonneg _) (by norm_num)]

theorem initialGap (j i : CubicSite) (h : depth j < depth i) :
    ‖(control j 2).chi i 2 - (Stage2.history 0 2).chi i 2‖ ≤ 2 := by
  have old : same (control j 0) (Stage2.history 0 0) i := by
    simp [PulseWake.control,lit,setup,Flyby.pair,packet,cross,evolve,Dynamic.join,same,not_le.mpr h]
  have now := PulseWake.ahead j i 0 (by omega)
  have f : Stage1.FreelyEvolves Wave.tick (control j) := launched _ _ _ _ _
  have ax := (Marker.axialUpdate f environment.self_of_nhds.1 0 i old now).2
  have al (d : C19Neighbor) (hd : 0 ≤ c19Coord 1 d + c19Coord 2 d) :=
    (PulseWake.ahead j (nb i d) 0 (by rw [stepDepth]; omega)).2
  rw [ax,norm_mul,gainNorm]
  exact (mul_le_mul_of_nonneg_left (Marker.lapLimit i now.2 al (fun _ => PulseWake.seedCap j _))
    (by norm_num : (0:ℝ) ≤ 2/361)).trans (by norm_num)

theorem lapBound (x y : CubicSite → C3) (i : CubicSite)
    (a : x i = y i) (b : ∀ d, ‖x (nb i d) 2 - y (nb i d) 2‖ ≤ 2) :
    ‖lap y i 2 - lap x i 2‖ ≤ 24*2 := by
  unfold lap scalarC19Laplacian
  rw [← Finset.sum_sub_distrib,← Carrier.total,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro d _
  simp only [a,← mul_sub,sub_sub_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (wPos d).le]
  exact mul_le_mul_of_nonneg_left (b d) (wPos d).le

theorem axis (j i : CubicSite) (h : depth j+3 ≤ depth i) :
    (control j 3).psi i 2 = (Stage2.history 0 3).psi i 2 ∧
    137/10 ≤ ‖(control j 3).chi i 2‖ ∧ ‖(control j 3).chi i 2‖ ≤ 15.44 := by
  have u := PulseWake.ahead j i 0 (by omega)
  have v := PulseWake.ahead j i 1 (by omega)
  have f : Stage1.FreelyEvolves Wave.tick (control j) := launched _ _ _ _ _
  obtain ⟨a,b⟩ := Marker.axialUpdate f environment.self_of_nhds.1 1 i u v
  refine ⟨a,?_⟩
  have k : ‖(control j 3).chi i 2 - (Stage2.history 0 3).chi i 2‖ ≤ 3/10 := by
    rw [b,norm_mul,gainNorm]
    apply le_trans (mul_le_mul_of_nonneg_left (lapBound _ _ i v.2 (fun d =>
      initialGap j (nb i d) (by rw [stepDepth]; have := (Dynamic.bounds d).1; omega))) (by norm_num))
    norm_num
  have c := norm_sub_norm_le ((Stage2.history 0 3).chi i 2) ((control j 3).chi i 2)
  rw [norm_sub_rev] at c
  have d := norm_sub_norm_le ((control j 3).chi i 2) ((Stage2.history 0 3).chi i 2)
  rw [(environment.self_of_nhds.2 3 i).1] at d
  norm_num [rad,Stage2.radius] at d
  constructor <;> linarith only [k,c,d,(environment.self_of_nhds.1.radius 3 i).1]

theorem pairDensity (v : C3) (z : v 1 = 0) :
    density v = ‖v 0‖^2 + ‖v 2‖^2 := by
  simp [density,Fin.sum_univ_succ,z,Complex.normSq_eq_norm_sq]

theorem densities (j i : CubicSite) (h : depth j+3 ≤ depth i) :
    let q := control j 3
    (62 ≤ density (q.psi i) ∧ density (q.psi i) ≤ 65) ∧
    (187 ≤ density (q.chi i) ∧ density (q.chi i) ≤ 325) := by
  have b := small j i h
  have v := PulseWake.transverse j i h
  have p : ‖(control j 3).psi i 0‖ ≤ 1 := by linarith only [b,v]
  have a := axis j i h
  have t := (PulseWake.rimCap j i 1 (by omega)).1
  have f := (environment.self_of_nhds.2 3 i).2
  rw [Matter.popZero] at f
  have z : CoreSplit.plane (control j 3) := planar j 0 3
  dsimp only
  rw [pairDensity _ (z i).1,pairDensity _ (z i).2,a.1,f]
  constructor
  · constructor <;> linarith only [Stability.bathRange.1,Stability.bathRange.2,
      sq_nonneg ‖(control j 3).psi i 0‖,pow_le_pow_left₀ (norm_nonneg _) p 2]
  · constructor <;> linarith only [sq_nonneg ‖(control j 3).chi i 0‖,
      pow_le_pow_left₀ (by norm_num) a.2.1 2,pow_le_pow_left₀ (norm_nonneg _) t 2,
      pow_le_pow_left₀ (norm_nonneg _) b 2]

def weight (q : Q) (i : CubicSite) :=
  2 - (48 + density (q.psi i) + Stage2.w (density (q.chi i))) / 361

theorem weightBounds (j i : CubicSite) (h : depth j+3 ≤ depth i) :
    5/3 ≤ weight (control j 3) i ∧ weight (control j 3) i ≤ 9/5 := by
  obtain ⟨⟨a,b⟩,⟨r,s⟩⟩ := densities j i h
  let c := density ((control j 3).chi i)
  have p : 0 ≤ 361-c := by unfold c; linarith
  have m : 361-c ≤ 174 := by unfold c; linarith
  have lo : -31 ≤ Stage2.w c := by
    rw [Stage2.w,show c - 19^2 = -(361-c) by ring]
    linarith only [pow_le_pow_left₀ p m 5]
  have hi : Stage2.w c ≤ 0 := by
    rw [Stage2.w,show c - 19^2 = -(361-c) by ring]
    linarith only [pow_nonneg p 5]
  unfold c at lo hi
  unfold weight
  constructor <;> linarith only [a,b,lo,hi]

open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Joint
open LightDeflection.PulseSlice (skewPart variation)

def bonds (q : Q) (i : CubicSite) :=
  (2 * ∑ d : C19Neighbor, (c19Weight d:ℂ)*q.chi (nb i d) 0 -
    2*star (q.psi i 2)*lap (W q) i 1 /361)/361

theorem diagonal (q : Q) (i : CubicSite) :
    lap q.chi i 0 = 24*q.chi i 0 -
      ∑ d : C19Neighbor, (c19Weight d:ℂ)*q.chi (nb i d) 0 := by
  simp only [lap,scalarC19Laplacian,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,
    ← Complex.ofReal_sum,Carrier.total]
  push_cast
  rfl

theorem update (j i : CubicSite) (s : ℝ) (h : depth j+3 ≤ depth i) :
    let q := lit (setup j) s 3
    launchField j s 4 i = (weight q i:ℂ) * launchField j s 3 i + bonds q i := by
  have a : PulseFront.tip j 1 < depth i := by norm_num [PulseFront.tip]; omega
  have b : (lit (setup j) s 2).chi i 0 = 0 :=
    (PulseFront.outside j i 1 s (by have := abs_nonneg (lateral i-lateral j); omega) 1 le_rfl).2
  have f : Stage1.FreelyEvolves Wave.tick (lit (setup j) s) := launched _ _ _ _ _
  let q := lit (setup j) s 3
  change (lit (setup j) s (2+2)).chi i 0 = (weight q i:ℂ)*q.chi i 0 + bonds q i
  rw [forced f 2]
  change (advance (1/19) (lit (setup j) s 2) q).chi i 0 = _
  rw [(CoreSplit.fields _ q (planar j s 3) i).2.1,b,diagonal]
  unfold weight bonds
  push_cast
  ring

def A (j i : CubicSite) := weight (control j 3) i
def z (j i : CubicSite) := launchField j 0 3 i

theorem symmetry (j i : CubicSite) :
    A j (mirror (lateral j) i) = A j i ∧ z j (mirror (lateral j) i) = z j i := by
  have e := packetMirror exampleLaunch (Real.pi/3) (tandem j) (depth j)
    (s:=0) (b:=lateral j) (Or.inr rfl) 3
  rw [tandemSymmetry] at e
  change control j 3 = viewed (lateral j) (control j 3) at e
  have a := congrArg (fun q : Q => q.psi i) e.symm
  have b := congrArg (fun q : Q => q.chi i) e.symm
  simp only [viewed,Function.comp_apply] at a b
  constructor
  · unfold A weight
    rw [a,b]
  · change (control j 3).chi (mirror (lateral j) i) 0 = (control j 3).chi i 0
    rw [b]

def coupling (q : Q) (i : CubicSite) := ‖q.psi i 0‖^2 + Stage2.w (density (q.chi i))

theorem localDensity (j i : CubicSite) (h : depth j+3 ≤ depth i) :
    ∀ᶠ s : ℝ in 𝓝 0, let q := lit (setup j) s 3
      weight q i = 2 - (48 + pop s i + coupling q i)/361 := by
  filter_upwards [environment] with s hs
  have al (k : ℕ) (hk : depth j + 2*(k:ℤ) < depth i) :
      same (lit (setup j) s (k+1)) (Stage2.history s (k+1)) i :=
    (cone (show Stage1.FreelyEvolves Wave.tick (source exampleLaunch (Real.pi/3) (tandem j))
      from free _ _ _) hs.1.free k i).2 hk
  have f : Stage1.FreelyEvolves Wave.tick (lit (setup j) s) := launched _ _ _ _ _
  have a := (Marker.axialUpdate f hs.1 1 i (al 0 (by omega)) (al 1 (by omega))).1
  dsimp only
  rw [weight,pairDensity _ (planar j s 3 i).1,a,(hs.2 3 i).2,coupling]
  ring

def rest (j i : CubicSite) (s : ℝ) :=
  let q := lit (setup j) s 3
  bonds q i + ((coupling (control j 3) i - coupling q i:ℝ):ℂ) * launchField j s 3 i /361

def direct (j i : CubicSite) (s : ℝ) :=
  ((pop s i - Stage2.bath:ℝ):ℂ) * launchField j s 3 i

theorem splitLocal (j i : CubicSite) (h : depth j+3 ≤ depth i) :
    ∀ᶠ s : ℝ in 𝓝 0, rest j i s = launchField j s 4 i -
      (A j i:ℂ)*launchField j s 3 i + direct j i s /361 := by
  have a : A j i = 2 - (48 + pop 0 i + coupling (control j 3) i)/361 :=
    (localDensity j i h).self_of_nhds
  filter_upwards [localDensity j i h] with s hs
  dsimp only at hs
  rw [update j i s h,hs,a,Matter.popZero]
  unfold rest direct
  dsimp only [PulseWake.control]
  push_cast
  ring

theorem directRate (j i : CubicSite) :
    HasDerivAt (direct j i) ((matterSlope i:ℂ)*z j i) 0 := by
  have a := ((PulseResponse.densityRate i).sub_const Stage2.bath).ofReal_comp.mul
    (OpticalReflection.response (setup j) 3 i)
  simp only [Matter.popZero,sub_self,Complex.ofReal_zero,zero_mul,add_zero] at a
  exact a

def half (j i : CubicSite) := (matterSlope i - matterSlope (mirror (lateral j) i))/2
def change (j i : CubicSite) := deriv (skewPart j (rest j) i) 0

theorem sourceRate (j i : CubicSite) :
    HasDerivAt (skewPart j (direct j) i) ((half j i:ℂ)*z j i) 0 := by
  have a := ((directRate j i).sub (directRate j (mirror (lateral j) i))).div_const 2
  rw [(symmetry j i).2] at a
  convert a using 1
  · rfl
  unfold half
  push_cast
  ring

theorem oddUpdate (j i : CubicSite) (h : depth j+3 ≤ depth i) :
    odd j 4 i = (A j i:ℂ)*odd j 3 i - (half j i:ℂ)*z j i /361 + change j i := by
  have a := ((PulseSlice.response j i 4).sub
    ((PulseSlice.response j i 3).const_mul (A j i:ℂ))).add ((sourceRate j i).div_const 361)
  have b : HasDerivAt (skewPart j (rest j) i)
      (odd j 4 i - (A j i:ℂ)*odd j 3 i + (half j i:ℂ)*z j i /361) 0 := by
    apply a.congr_of_eventuallyEq
    filter_upwards [splitLocal j i h,splitLocal j (mirror (lateral j) i)
      (by rwa [sameDepth])] with s e f
    simp only [Pi.add_apply,Pi.sub_apply,variation,skewPart,e,f,
      (symmetry j i).1]
    ring
  rw [change,b.deriv]
  ring

def localTerm (j i : CubicSite) :=
  A j i ^ 2 * prior j i - A j i * half j i * Complex.normSq (z j i) /361

def interaction (j i : CubicSite) :=
  dotR (bonds (control j 3) i) (odd j 4 i) + A j i * dotR (z j i) (change j i)

theorem project (a b : ℝ) (x y u v t : ℂ)
    (e : v = (a:ℂ)*y - (b:ℂ)*x/361 + t) :
    dotR ((a:ℂ)*x + u) v = (a^2*dotR x y - a*b*Complex.normSq x/361) +
      (dotR u v + a * dotR x t) := by
  subst v
  simp [dotR,Complex.mul_re,Complex.mul_im,Complex.normSq_apply,div_eq_mul_inv]
  ring

theorem balance (j i : CubicSite) (h : depth j+3 ≤ depth i) :
    PulseSlice.contrast j i = localTerm j i + interaction j i := by
  rw [PulseSlice.contrast,update j i 0 h]
  exact project (A j i) (half j i) (z j i) (odd j 3 i) (bonds (control j 3) i)
    (odd j 4 i) (change j i) (oddUpdate j i h)

theorem backSide (i : CubicSite) : lateral (back i) = lateral i := by
  rw [back,lateralStep,show skew 14 = 0 by rfl,add_zero]

theorem pathDifference (j i : CubicSite) (h : depth i = depth j+3) :
    (∑ d, pathRate j i d) - (∑ d, pathRate j (mirror (lateral j) i) d) =
      rayWeight j (back i) * (2*half j i + half j (back i)) /361 := by
  have off : nb (back i) 14 ≠ j := by
    change back (back i) ≠ j
    intro e
    have r := congrArg depth e
    rw [retreat,retreat,h] at r
    omega
  have a : (∑ d : C19Neighbor, (if nb (back i) d = j then c19Weight d else 0) *
      half j i /361) = rayWeight j (back i)*half j i /361 := by
    rw [rayWeight,Finset.sum_mul,Finset.sum_div]
  have b : (∑ d : C19Neighbor, if d = 14 then
      rayWeight j (back i)*(half j i + half j (back i))/361 else 0) =
      rayWeight j (back i)*(half j i + half j (back i))/361 := by simp
  rw [rateFlip,← Finset.sum_sub_distrib]
  refine Eq.trans ?_ ((congrArg₂ (· + ·) a b).trans (by ring))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  have up : depth j < depth (nb i d) := by rw [stepDepth]; have := (Dynamic.bounds d).1; omega
  rw [pathRate,pathRate,massFlip,← mirroredNeighbor,sameDepth,ite_eq_left up,ite_eq_left up,
    pathMass]
  by_cases hd : d = 14
  · subst d
    rw [ite_eq_right off,ite_eq_left rfl,show c19Weight 14 = 1 by norm_num [c19Weight]]
    unfold half back
    ring
  · have e : depth j + 2 ≤ depth (nb i d) := by
      rw [stepDepth]; have := (Dynamic.bounds d).2.2 hd; omega
    have k : back (nb i d) = nb (back i) d := commuteStep i d 14
    rw [PulseSlice.ray j _ e,k,ite_eq_right hd]
    split
    · next eq =>
      have l : lateral (nb i d) = lateral j := by rw [← backSide (nb i d),k,eq]
      rw [fixedMirror l]
      unfold half
      ring
    · ring

theorem priorExact (j i : CubicSite) (h : depth i = depth j+3) :
    4 * PulseSlice.factor * 361 * prior j i =
      Complex.normSq (z j i) * (2*half j i + half j (back i)) := by
  have e : PulseFront.gap j 2 i = 4 * prior j i := rfl
  by_cases m : lateral i = lateral j
  · have a := PulseFront.gapFlip j 2 i
    rw [fixedMirror m,e] at a
    have p : prior j i = 0 := by linarith
    rw [p,half,half,fixedMirror m,fixedMirror (show lateral (back i) = lateral j by rw [backSide,m])]
    ring
  have mr : lateral (mirror (lateral j) i) ≠ lateral j := by
    simp [lateral,mirror] at m ⊢; omega
  have a := powerDifferential j i (by omega) m
  have b := powerDifferential j (mirror (lateral j) i) (by rw [sameDepth]; omega) mr
  have r : 4 * prior j i = powerRate j i - powerRate j (mirror (lateral j) i) := by
    rw [← e,← (PulseFront.gapRate j 2 i).deriv]
    exact (a.fun_sub b).deriv
  rw [powerRate,powerRate,baseFlip,← mul_sub,← mul_sub,pathDifference j i h] at r
  change 4 * prior j i = Complex.normSq (launchGain j) *
    (2 * PulseWake.shape j i * _) at r
  rw [PulseSlice.orders j i h] at r
  rw [z,PulseWake.aligned h.ge,PulseSlice.orders j i h,map_mul,Complex.normSq_ofReal]
  linear_combination PulseSlice.factor * 361 * r

theorem weighted (j i : CubicSite) (hj : 0 < lateral j) :
    arm (lateral j) i * half j i ≤ 0 := by
  unfold arm half
  rcases lt_trichotomy (lateral i) (lateral j) with l|l|l
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast l.le))
      (by linarith only [slopeOrder hj l])
  · simp [l]
  · have a : lateral (mirror (lateral j) i) < lateral j := by
      simp [lateral,mirror] at l ⊢; omega
    have b := slopeOrder hj a
    rw [twice] at b
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (by exact_mod_cast l.le))
      (by linarith only [b])

def earlier (j i : CubicSite) := arm (lateral j) i * prior j i
def axial (j i : CubicSite) := -arm (lateral j) i * half j i * Complex.normSq (z j i) /361


theorem sharp (j i : CubicSite) (h : depth j+3 ≤ depth i) :
    1.706 ≤ A j i := by
  have p : ‖(control j 3).psi i 0‖ ≤ 1/40 := by
    linarith only [small j i h,PulseWake.transverse j i h]
  have c := (axis j i h).2.2
  have b : Stage2.bath ≤ 62.7 := by norm_num [Stage2.bath,Stage2.slope,Stage2.w]
  let r := density ((control j 3).chi i)
  have low : 122 ≤ 361-r := by
    rw [show r = _ from pairDensity _ (planar j 0 3 i).2]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) (small j i h) 2,
      pow_le_pow_left₀ (norm_nonneg _) c 2]
  have w : Stage2.w r ≤ -4.77 := by
    rw [Stage2.w,show r - 19^2 = -(361-r) by ring]
    linarith only [pow_le_pow_left₀ (by norm_num) low 5]
  have a : A j i = 2 - (48 + pop 0 i + coupling (control j 3) i)/361 :=
    (localDensity j i h).self_of_nhds
  rw [a,Matter.popZero,coupling]
  unfold r at w
  linarith only [w,b,pow_le_pow_left₀ (norm_nonneg _) p 2]

/-- Only the double lateral step can cross the mirror. Its value is the negative
of the central value, so the positive half-space sum costs at most 25. -/
def posBond (b : ℤ) (i : CubicSite) (d : C19Neighbor) :=
  c19Weight d * max (greenDiff b (nb i d)) 0

theorem positive {b : ℤ} (hb : 0 < b) {i : CubicSite} (hi : lateral i < b) :
    0 < greenDiff b i := sub_pos.mpr (greenOrder hb i hi)

theorem posBound {b : ℤ} (hb : 0 < b) {i : CubicSite} (hi : lateral i < b) :
    ∑ d, posBond b i d ≤ 25 * greenDiff b i := by
  have p : 0 < greenDiff b i := sub_pos.mpr (greenOrder hb i hi)
  have a : (∑ d, c19Weight d * greenDiff b (nb i d)) ≤ 24 * greenDiff b i := by
    have e : 0 ≤ radialLaplacian infiniteGeometry (greenDiff b) i := by
      rw [greenEquation hb i hi]; split <;> norm_num
    have r : 24 * greenDiff b i - (∑ d, c19Weight d * greenDiff b (nb i d)) =
        6 * radialLaplacian infiniteGeometry (greenDiff b) i := by
      rw [← Carrier.total,Finset.sum_mul,← Finset.sum_sub_distrib,radialLaplacian,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      unfold normalizedWeight nb
      ring
    linarith
  have m : ∑ d, posBond b i d ≤ ∑ d, (c19Weight d * greenDiff b (nb i d) +
      if d = 16 then greenDiff b i else 0) := by
    apply Finset.sum_le_sum
    intro d _
    unfold posBond
    rcases lt_trichotomy (lateral (nb i d)) b with l|l|l
    · rw [max_eq_left (positive hb l).le]
      split <;> linarith
    · rw [greenDiff,fixedMirror l,sub_self,max_self]
      split <;> linarith
    · have r : c19Coord 1 d-c19Coord 2 d ≤ 2 ∧
          (c19Coord 1 d-c19Coord 2 d = 2 → d = 16) :=
        (show ∀ d, c19Coord 1 d-c19Coord 2 d ≤ 2 ∧
          (c19Coord 1 d-c19Coord 2 d = 2 → d = 16) by decide) d
      simp only [lateral,stepAt] at hi l
      have t : d = 16 := r.2 (by omega)
      subst d
      have eq : nb i 16 = mirror b i := by
        funext k
        fin_cases k <;> norm_num [mirror,stepAt,c19Coord] <;> omega
      rw [eq,show greenDiff b (mirror b i) = -greenDiff b i by
        rw [greenDiff,greenDiff,twice];ring,max_eq_right (neg_nonpos.mpr p.le),
        show c19Weight 16 = 1 by norm_num [c19Weight],ite_eq_left rfl]
      linarith
  rw [Finset.sum_add_distrib] at m
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at m
  linarith

theorem greenStep {b : ℤ} (hb : 0 < b) {i : CubicSite} (hi : lateral i < b) (d : C19Neighbor) :
    c19Weight d * greenDiff b (nb i d) ≤ 25 * greenDiff b i := by
  apply le_trans _ (posBound hb hi)
  apply le_trans _ (Finset.single_le_sum (f:=posBond b i) (fun e _ =>
    mul_nonneg (wPos e).le (le_max_right _ _)) (Finset.mem_univ d))
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) (wPos d).le

theorem greenBack {b : ℤ} (hb : 0 < b) {i : CubicSite} (hi : lateral i < b) :
    (31/625)*greenDiff b i ≤ greenDiff b (back i) := by
  have h : lateral (back i) < b := by rwa [backSide]
  have a : ∑ d ∈ ({4,11,13,17} : Finset C19Neighbor), posBond b (back i) d ≤
      25 * greenDiff b (back i) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun d _ _ =>
      mul_nonneg (wPos d).le (le_max_right _ _))).trans (posBound hb h)
  have link (d e : C19Neighbor) (k : skew d = -1) (z : nb (nb (back i) d) e = i) :
      c19Weight d * c19Weight e * greenDiff b i ≤ 25 * posBond b (back i) d := by
    have l : lateral (nb (back i) d) < b := by rw [lateralStep,k]; omega
    have t := greenStep hb l e
    rw [z] at t
    unfold posBond
    rw [max_eq_left (positive hb l).le]
    linarith only [mul_le_mul_of_nonneg_left t (wPos d).le]
  have k := link 4 2 rfl (by funext k; fin_cases k <;> norm_num [back,stepAt,c19Coord])
  have r := link 11 9 rfl (by funext k; fin_cases k <;> norm_num [back,stepAt,c19Coord])
  have s := link 13 7 rfl (by funext k; fin_cases k <;> norm_num [back,stepAt,c19Coord])
  have t : posBond b (back i) 17 = greenDiff b i := by
    rw [posBond,show nb (back i) 17 = i from reverseSite i 14,
      max_eq_left (positive hb hi).le]
    norm_num [c19Weight]
  norm_num [c19Weight] at k r s
  norm_num [Finset.sum_insert,t] at a
  linarith

theorem halfGreen (j i : CubicSite) (h : depth i < 0) :
    half j i = (χref*Stage2.slope) * greenDiff (lateral j) i := by
  have n (l : CubicSite) (t : depth l < 0) : l ≠ 0 := by
    intro e
    rw [e,show depth 0 = 0 by rfl] at t
    omega
  rw [half,matterSlope,matterSlope,ite_eq_right (n i h),ite_eq_right (n _ (by rwa [sameDepth]))]
  unfold P1 greenDiff
  ring

theorem halfBack (j i : CubicSite) (hj : 0 < lateral j) (h : depth i < 0)
    (l : lateral i < lateral j) : (31/625)*half j i ≤ half j (back i) := by
  rw [halfGreen j i h,halfGreen j _ (by rw [retreat];omega),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (greenBack hj l) (by norm_num [Stage2.slope])

theorem sideBound (j i : CubicSite) (hj : 0 < lateral j) (h : depth i < 0) :
    arm (lateral j) i * half j (back i) ≤ (31/625) * (arm (lateral j) i * half j i) := by
  rw [mul_left_comm (31/625:ℝ)]
  rcases lt_trichotomy (lateral i) (lateral j) with l|l|l
  · exact mul_le_mul_of_nonpos_left (halfBack j i hj h l)
      (sub_nonpos.mpr (by exact_mod_cast l.le))
  · simp [arm,l]
  · have a : lateral (mirror (lateral j) i) < lateral j := by
      simp [lateral,mirror] at l ⊢; omega
    have b := halfBack j _ hj (by rwa [sameDepth]) a
    have k : mirror (lateral j) (back i) = back (mirror (lateral j) i) :=
      mirroredNeighbor (lateral j) i 14
    rw [← k,half,half,twice,twice] at b
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (by exact_mod_cast l.le))
    unfold half
    linarith

theorem axialBound (j i : CubicSite) (hj : 0 < lateral j) (h : depth i = depth j+3)
    (far : depth j+6 < 0) :
    0 ≤ axial j i ∧ (2 + 31/625) * axial j i ≤ 4 * PulseSlice.factor * (-earlier j i) := by
  have u := weighted j i hj
  have v := sideBound j i hj (by omega)
  have p := Complex.normSq_nonneg (z j i)
  unfold axial earlier
  constructor
  · rw [neg_mul]
    exact div_nonneg (mul_nonneg (neg_nonneg.mpr u) p) (by norm_num)
  · have d := congrArg (fun x : ℝ => arm (lateral j) i * x) (priorExact j i h)
    linarith only [d,mul_le_mul_of_nonneg_right v p]

theorem factorBounds : 1 ≤ PulseSlice.factor ∧ PulseSlice.factor ≤ 423.7/361 := by
  have b : Stage2.bath ≤ 62.7 := by norm_num [Stage2.bath,Stage2.slope,Stage2.w]
  unfold PulseSlice.factor
  constructor <;> linarith only [Stability.bathRange.1,b]

theorem localBounds (j i : CubicSite) (hj : 0 < lateral j) (h : depth i = depth j+3)
    (far : depth j+6 < 0) :
    (81/25)*earlier j i ≤ arm (lateral j) i * localTerm j i ∧
    arm (lateral j) i * localTerm j i ≤ 0.998*(-earlier j i) := by
  obtain ⟨p,q⟩ := axialBound j i hj h far
  have w : 1.706 ≤ A j i ∧ A j i ≤ 9/5 := ⟨sharp j i h.ge,(weightBounds j i h.ge).2⟩
  have n : 0 ≤ -earlier j i := nonneg_of_mul_nonneg_right
    ((mul_nonneg (by norm_num) p).trans q) (by linarith only [factorBounds.1])
  have k : 0 ≤ A j i := by linarith only [w.1]
  have eq : arm (lateral j) i * localTerm j i =
      A j i^2 * earlier j i + A j i * axial j i := by unfold localTerm earlier axial; ring
  rw [eq]
  have bound : 4*PulseSlice.factor * A j i ≤ (2+31/625)*(A j i^2+0.998) := by
    nlinarith only [w.1,sq_nonneg (A j i - 1.706),mul_le_mul_of_nonneg_left factorBounds.2 k]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ k w.2 2) n,mul_nonneg k p]
  · linarith only [mul_le_mul_of_nonneg_left q k,mul_le_mul_of_nonneg_right bound n]

open LightDeflection.PulseSlice (inside forwardRatio)

def localLayer (j : CubicSite) := layer j (depth j+3) (localTerm j)
def bondsLayer (j : CubicSite) := layer j (depth j+3) (interaction j)

theorem splitLayer (j : CubicSite) :
    PulseSlice.band j 3 = localLayer j + bondsLayer j := by
  unfold PulseSlice.band localLayer bondsLayer PulseSlice.layer
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split
  · next h => rw [balance j i h.ge,mul_add]
  · ring

theorem layerBounds (j : CubicSite) (hj : 0 < lateral j) (far : depth j+6 < 0) :
    (81/25)*old j ≤ localLayer j ∧ localLayer j ≤ -0.998*old j := by
  rw [← PulseSlice.priorLayer]
  unfold localLayer PulseSlice.layer
  rw [Finset.mul_sum,Finset.mul_sum]
  constructor <;> apply Finset.sum_le_sum <;> intro i _ <;> split
  · next h => exact (localBounds j i hj h far).1
  · simp
  · next h =>
    have k := (localBounds j i hj h far).2
    unfold earlier at k
    linarith only [k]
  · simp

/-- The partially evaluated near numerator, before the remaining interactions. -/
def nearPart (j : CubicSite) :=
  (727/722)*old j + (343/361)*inside j + localLayer j

def farPart (j : CubicSite) := (18/361)*inside j

theorem inward (j : CubicSite) (hj : 0 < lateral j) (far : depth j+6 < 0) :
    nearPart j < 0.0108 * old j ∧ nearPart j < 0 ∧ farPart j < 0 := by
  have n := PulseSlice.firstNeg j hj
  have m := (PulseSlice.rangeBound j hj far).1
  rw [le_div_iff_of_neg n] at m
  unfold nearPart farPart
  refine ⟨?_,?_,?_⟩ <;> linarith only [n,m,(layerBounds j hj far).2]

def remainder (j : CubicSite) :=
  bondsLayer j +
    (9-forwardRatio j) * layer j (depth j+4)
      (fun i => dotR (launchField j 0 4 i) (PulseSlice.change j i)) -
    PulseSlice.mix j (PulseSlice.areaRate j) + 9*(1+forwardRatio j)*PulseSlice.loss j

theorem direction (j : CubicSite) (ω : ℝ) :
    Joint.slopeAt (PulseTail.tandemShot j 3) ω (PulseRecord.span j) < 0 ↔
      forwardRatio j * farPart j - nearPart j < remainder j := by
  rw [PulseSlice.direction]
  unfold PulseSlice.retained PulseSlice.work farPart nearPart remainder
  constructor <;> intro a <;> linarith only [a,PulseSlice.history j,splitLayer j]

theorem necessary (j : CubicSite) (hj : 0 < lateral j) (far : depth j+6 < 0) (ω : ℝ)
    (turn : Joint.slopeAt (PulseTail.tandemShot j 3) ω (PulseRecord.span j) < 0) :
    31 < forwardRatio j ∨ 0 < remainder j := by
  by_cases r : 31 < forwardRatio j
  · exact Or.inl r
  right
  have n := PulseSlice.firstNeg j hj
  have m := (PulseSlice.rangeBound j hj far).2
  rw [div_le_iff_of_neg n] at m
  have a := mul_le_mul_of_nonpos_right (le_of_not_gt r) (inward j hj far).2.2.le
  have k := (direction j ω).mp turn
  unfold nearPart farPart at a k
  linarith only [n,m,a,k,(layerBounds j hj far).2]

end LightDeflection.PulseRegulation
