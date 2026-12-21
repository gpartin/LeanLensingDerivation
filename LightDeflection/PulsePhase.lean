import LightDeflection.PulseWake
import LightDeflection.PushLaunch
import LightDeflection.BodyBeat
noncomputable section
namespace LightDeflection.PulsePhase
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.Joint LightDeflection.PulseWake
open LightDeflection.PulseTail (tandemShot)
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1200000

def ratio := 2*Stage2.bath*(1-Stage2.slope)/(361*Stage2.slope*Matter.S)

theorem size : 0 ≤ ratio ∧ ratio ≤ 3/2 := by
  have s : 0.8 < Matter.S := by nlinarith [Matter.positiveS,Matter.Ssq,Matter.rangeU.1]
  have p : 0 < 361*Stage2.slope*Matter.S :=
    mul_pos (by norm_num [Stage2.slope]) Matter.positiveS
  unfold ratio
  constructor
  · exact div_nonneg (by norm_num [Stage2.bath,Stage2.slope,Stage2.w]) p.le
  · rw [div_le_iff₀ p]
    norm_num [Stage2.bath,Stage2.slope,Stage2.w]
    linarith

theorem skewRate (i l : CubicSite) (hi : i ≠ 0) (hl : l ≠ 0) :
    HasDerivAt (fun s => (star (matter2 i s) * matter2 l s).im)
      (ratio * (matterSlope i - matterSlope l) / 2) 0 := by
  have root (u : CubicSite) := (PulseResponse.densityRate u).sqrt
    (Matter.popPositive u).self_of_nhds.ne'
  have deriv := ((root i).mul (root l)).mul (Matter.beatRate i l hi hl 2).2
  have val (u : CubicSite) : pop 0 u = Stage2.bath := by
    simp [pop,Stage2.population,Stage2.radius,Stage2.K]
  simp only [Matter.beatZero,one_pow,Complex.one_im,mul_zero,zero_add,Pi.mul_apply,val,← sq,
    Real.sq_sqrt Stage2.background_interior.1.le] at deriv
  have e : Stage2.bath * ((2:ℕ) * (-(Matter.H*Matter.g) *
      (Matter.dclock l-Matter.dclock i)/Matter.S)) =
      ratio * (matterSlope i - matterSlope l)/2 := by
    simp only [matterSlope,ite_eq_right hi,ite_eq_right hl,mul_zero,zero_div,add_zero,
      P1,Matter.dclock,ratio,Matter.H,Matter.g]
    norm_num [Stage2.slope]
    field_simp
    ring
  rw [← e]
  apply deriv.congr_of_eventuallyEq
  filter_upwards [Matter.bathMatter i 2,Matter.bathMatter l 2] with s a b
  change (star ((Stage2.history s 2).psi i 2) * (Stage2.history s 2).psi l 2).im = _
  rw [a,b]
  simp only [star_mul',star_pow,Complex.star_def,Complex.conj_ofReal,Matter.beat,mul_pow]
  simp [Complex.mul_re,Complex.mul_im]
  ring

def twist (j i : CubicSite) (d : C19Neighbor) :=
  pathMass j i d * (ratio * (matterSlope i - matterSlope (nb i d))/2/361)

def exterior (i : CubicSite) := depth i + 2 < 0

theorem imPaths (j i : CubicSite) (h : depth j+3 ≤ depth i) (a : exterior i) :
    HasDerivAt (fun s => (pathsTo j i s).im) (∑ d, twist j i d) 0 := by
  simp only [pathsTo,Complex.im_sum]
  apply HasDerivAt.fun_sum
  intro d _
  have lo : depth j < depth (nb i d) := by rw [stepDepth]; have := (Dynamic.bounds d).1; omega
  have hi : i ≠ 0 := by intro e; rw [e] at a; exact (by unfold exterior; decide : ¬exterior 0) a
  have hl : nb i d ≠ 0 := by
    intro e
    have q := congrArg depth e
    rw [stepDepth,show depth 0 = 0 by rfl] at q
    have r : c19Coord 1 d + c19Coord 2 d ≤ 2 := (Dynamic.bounds d).2.1
    unfold exterior at a; omega
  convert (((skewRate i (nb i d) hi hl).div_const 361).const_mul (pathMass j i d)) using 1
  funext s
  simp [bathAt,lo,yc,Complex.mul_im,div_eq_mul_inv]
  rfl

def response (j i : CubicSite) : ℂ :=
  ↑(∑ d, pathRate j i d) + ↑(∑ d, twist j i d) * Complex.I

theorem derivative (j i : CubicSite) (h : depth j+3 ≤ depth i) (a : exterior i) :
    twiceSummed (OpticalReflection.sensitivity (setup j)) 3 i = launchGain j * response j i := by
  have v : HasDerivAt (pathsTo j i) (response j i) 0 := by
    convert (pathDifferential j i).ofReal_comp.add
      ((imPaths j i h a).ofReal_comp.mul_const Complex.I) using 1
    funext s
    apply Complex.ext <;> simp
    rfl
  apply (OpticalReflection.response (setup j) 3 i).unique
  apply (v.const_mul (launchGain j)).congr_of_eventuallyEq
  filter_upwards [environment] with s hs
  exact forwardPaths hs.1 h

theorem perPath (j i : CubicSite) (hj : 0 < lateral j) (h : depth j+3 ≤ depth i)
    (side : lateral i < lateral j) (d : C19Neighbor) :
    |twist j i d - twist j (mirror (lateral j) i) (flipDir d)| ≤
      3/2 * (pathRate j i d - pathRate j (mirror (lateral j) i) (flipDir d)) := by
  have up : depth j < depth (nb i d) := by rw [stepDepth]; have := (Dynamic.bounds d).1; omega
  simp only [twist,pathRate,massFlip,← mirroredNeighbor,sameDepth,ite_eq_left up]
  by_cases live : rayWeight j (nb i d) = 0
  · simp [pathMass,live]
  have left := (slopeOrder hj side).le
  have right : matterSlope (mirror (lateral j) (nb i d)) ≤ matterSlope (nb i d) := by
    rcases (compatible (j:=j) (i:=i) (by omega) side d live).eq_or_lt with eq|lt
    · rw [fixedMirror eq]
    · exact (slopeOrder hj lt).le
  have p : 0 ≤ pathMass j i d := mul_nonneg (wPos _).le (rayNonneg _ _)
  have u := mul_nonneg p (sub_nonneg.mpr left)
  have v := mul_nonneg p (sub_nonneg.mpr right)
  apply abs_le.mpr
  constructor <;> linarith only [mul_nonneg size.1 u, mul_nonneg size.1 v,
    mul_le_mul_of_nonneg_right size.2 u, mul_le_mul_of_nonneg_right size.2 v,u,v]

theorem sector (j i : CubicSite) (hj : 0 < lateral j) (h : depth j+3 ≤ depth i)
    (side : lateral i < lateral j) :
    let u := response j i - response j (mirror (lateral j) i)
    |u.im| ≤ 3/2 * u.re := by
  have e : ∑ d, twist j (mirror (lateral j) i) d =
      ∑ d, twist j (mirror (lateral j) i) (flipDir d) :=
    (Fintype.sum_equiv flipDir _ _ (fun _ => rfl)).symm
  simp only [response,Complex.sub_im,Complex.sub_re,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,
    Complex.I_im,mul_one,mul_zero,zero_sub,neg_zero,zero_add,add_zero]
  rw [e,rateFlip,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => perPath j i hj h side d)

theorem normSector (u : ℂ) (h : |u.im| ≤ 3/2 * u.re) : ‖u‖ ≤ 2 * |u.re| := by
  have k := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at k
  have t : ‖u‖^2 ≤ (2 * |u.re|)^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,mul_pow,sq_abs]
    nlinarith [sq_nonneg u.re]
  exact le_of_sq_le_sq t (by positivity)

theorem mirrorNorm (j i : CubicSite) (hj : 0 < lateral j) (h : depth j+3 ≤ depth i) :
    let u := response j i - response j (mirror (lateral j) i)
    ‖u‖ ≤ 2 * |u.re| := by
  rcases lt_trichotomy (lateral i) (lateral j) with s|s|s
  · exact normSector _ (sector j i hj h s)
  · simp [fixedMirror s]
  · have r : lateral (mirror (lateral j) i) < lateral j := by simp [lateral,mirror] at s ⊢; omega
    have e := normSector _ (sector j (mirror (lateral j) i) hj (by rwa [sameDepth]) r)
    rw [twice,norm_sub_rev,Complex.sub_re,abs_sub_comm] at e
    simpa only [Complex.sub_re] using e

theorem oddFactor (j i : CubicSite) (h : depth j+3 ≤ depth i) (a : exterior i) :
    odd j 3 i = launchGain j * (response j i - response j (mirror (lateral j) i)) / 2 := by
  rw [odd,PulseTail.oddResponse]
  simp only [tandemShot,oddPart,derivative j i h a,
    derivative j (mirror (lateral j) i) (by rwa [sameDepth]) (by unfold exterior; rw [sameDepth]; exact a),
    mul_sub]

private theorem project (A u : ℂ) (h : ‖u‖ ≤ 2 * |u.re|) :
    ‖A‖ * ‖A*u/2‖ ≤ 2 * |dotR A (A*u/2)| := by
  have e : dotR A (A*u/2) = ‖A‖^2 * u.re / 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [dotR,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,div_eq_mul_inv]
    ring
  rw [e,abs_div,abs_mul,abs_of_nonneg (sq_nonneg _),norm_div,norm_mul]
  norm_num
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg ‖A‖)]

theorem projected (j i : CubicSite) (hj : 0 < lateral j) (h : depth j+3 ≤ depth i)
    (a : exterior i) :
    ‖launchGain j‖ * ‖odd j 3 i‖ ≤ 2 * |dotR (launchGain j) (odd j 3 i)| := by
  rw [oddFactor j i h a]
  exact project _ _ (mirrorNorm j i hj h)

private theorem angular (A v w : ℂ) (t : ℝ) (p : 0 ≤ t)
    (bound : ‖w‖ ≤ 136/361 * ‖Dynamic.gain * ((t:ℂ)*A)‖)
    (ang : ‖A‖ * ‖v‖ ≤ 2 * |dotR A v|) :
    |dotR w v| ≤ 272/361 * |dotR (Dynamic.gain * ((t:ℂ)*A)) v| := by
  have a : |dotR w v| ≤ ‖w‖ * ‖v‖ := by
    simpa only [dotR,norm_mul,norm_star] using Complex.abs_re_le_norm (w*star v)
  rw [norm_mul,gainNorm,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p] at bound
  rw [Receiver.gainTurn,scale,abs_mul,abs_mul,abs_of_nonneg p,abs_of_pos (by norm_num : (0:ℝ)<2/361)]
  apply a.trans
  apply (mul_le_mul_of_nonneg_right bound (norm_nonneg _)).trans
  linarith only [mul_le_mul_of_nonneg_left ang p]

theorem crossing (j i : CubicSite) (hj : 0 < lateral j) (far : depth j + 6 < 0)
    (d : C19Neighbor) (h : depth j+5 ≤ depth i ∧ depth (nb i d) < depth j+5) :
    let u := Flyby.offset (lateral j) i d
    |u * areaBond j i d| ≤ -(272/361) * (u * springBond j i d) := by
  have l := deepNeighbor h.1 d
  have e : exterior (nb i d) := by unfold exterior; omega
  have p : 0 ≤ totalShape j i :=
    Finset.sum_nonneg fun v _ => mul_nonneg (wPos _).le (positiveShape _ _)
  have a := angular _ _ _ _ p (areaCap h.1) (projected j (nb i d) hj l e)
  let u := Flyby.offset (lateral j) i d
  have neg : u * springBond j i d ≤ 0 := by
    rw [springBond,Receiver.gainTurn,scale]
    have b := mul_nonpos_of_nonneg_of_nonpos p (projection j i hj d h)
    unfold u
    linarith only [b]
  have b : |u * areaBond j i d| ≤ 272/361 * |u * springBond j i d| := by
    rw [areaBond,springBond,← mul_assoc u,← mul_assoc u,abs_mul (u * c19Weight d),abs_mul (u * c19Weight d)]
    linarith only [mul_le_mul_of_nonneg_left a (abs_nonneg (u * c19Weight d))]
  rw [abs_of_nonpos neg] at b
  exact b.trans_eq (by ring)

theorem margin (j : CubicSite) (hj : 0 < lateral j) (far : depth j + 6 < 0)
    {N : ℕ} (hn : 2 < N) :
    moment j N (PulseTail.partialBond (tandemShot j N) 3) ≤
      89/361 * moment j N (springBond j) := by
  rw [coupled j hn]
  unfold PulseWake.moment Flyby.plane
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d _
  split
  · next h => linarith only [(abs_le.mp (crossing j i hj far d h)).1]
  · simp

/-- Signed first interior moment, after removing the end-of-record terms.
This only covers the first three updates of the upstream receiver. -/
theorem inward (j : CubicSite) (hj : 0 < lateral j) (far : depth j + 6 < 0)
    {N : ℕ} (hn : 2 < N) :
    moment j N (PulseTail.partialBond (tandemShot j N) 3) < 0 :=
  (margin j hj far hn).trans_lt (mul_neg_of_pos_of_neg (by norm_num)
    (springInward j hj hn.le))

theorem normalized (j : CubicSite) (hj : 0 < lateral j) (far : depth j + 6 < 0)
    {N : ℕ} (hn : 2 < N) (forward : 0 < Carrier.net (setup j) 0 N (depth j+5) mass) :
    PulseTail.plane (tandemShot j N) 3 (depth j+5) < 0 :=
  div_neg_of_neg_of_pos (inward j hj far hn) forward

/-- At the maximal depth only the centerline can be reached, and there the
mirror difference vanishes identically. This holds at every cutoff. -/
theorem axialZero (j i : CubicSite) (m : ℕ) (h : PulseFront.tip j m ≤ depth i) :
    odd j (m+1) i = 0 := by
  by_cases s : lateral i = lateral j
  · rw [odd,PulseTail.oddResponse]
    simp only [tandemShot,oddPart,fixedMirror s,sub_self,zero_div]
  have quiet (l : CubicSite) (hl : PulseFront.tip j m ≤ depth l) (a : lateral l ≠ lateral j) :
      twiceSummed (OpticalReflection.sensitivity (setup j)) (m+1) l = 0 := by
    have e := OpticalReflection.response (setup j) (m+1) l
    have z : (fun s => OpticalReflection.wave (setup j) s (m+1) l) = fun _ : ℝ => (0:ℂ) := by
      funext u
      exact (PulseFront.outside j l m u (by
        have := abs_pos.mpr (sub_ne_zero.mpr a); omega) m le_rfl).2
    rw [z] at e
    exact e.unique (hasDerivAt_const _ _)
  have r : lateral (mirror (lateral j) i) ≠ lateral j := by simp [lateral,mirror] at s ⊢; omega
  rw [odd,PulseTail.oddResponse]
  simp only [tandemShot,oddPart,quiet i h s,quiet _ (by rwa [sameDepth]) r,sub_self,zero_div]

theorem edgeNumerator (j : CubicSite) {m N : ℕ} (hn : m < N) (t : ℤ)
    (h : PulseFront.tip j m + 2 ≤ t) :
    Flyby.plane (PulseFront.screen j N) t (Flyby.offset (lateral j))
      (PulseTail.partialBond (tandemShot j N) (m+1)) = 0 := by
  unfold Flyby.plane
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro d _
  split
  · next c =>
    have z : PulseFront.tip j m ≤ depth (nb i d) := by
      rw [stepDepth]; have := (Dynamic.bounds d).1; omega
    rw [relay j hn i (by omega) d,axialZero j _ m z]
    simp [dotR]
  · rfl

theorem edge (j : CubicSite) {m N : ℕ} (hn : m < N) (t : ℤ)
    (h : PulseFront.tip j m + 2 ≤ t) :
    PulseTail.plane (tandemShot j N) (m+1) t = 0 := by
  unfold PulseTail.plane
  rw [div_eq_zero_iff]
  exact Or.inl (edgeNumerator j hn t h)

theorem pair (j : CubicSite) (hj : 0 < lateral j) (far : depth j + 6 < 0)
    {N : ℕ} (hn : 2 < N) (forward : 0 < Carrier.net (setup j) 0 N (depth j+5) mass) :
    PulseTail.plane (tandemShot j N) 3 (depth j+5) < 0 ∧
    PulseTail.plane (tandemShot j N) 3 (depth j+6) = 0 :=
  ⟨normalized j hj far hn forward,edge j hn _ (by norm_num [PulseFront.tip]; omega)⟩

end LightDeflection.PulsePhase
