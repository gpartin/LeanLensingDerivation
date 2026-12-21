import LightDeflection.PulseRegulation
noncomputable section
namespace LightDeflection.PulseOverlap
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.PulseWake (control odd)
open LightDeflection.PulseSlice (feed areaRate skewPart forwardRatio old inside)
open LightDeflection.PulseRegulation (half)
open LightDeflection.Joint
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1200000

def clock := (3/2:ℝ)*PulsePhase.ratio
def link (a b : ℝ) : ℂ := ↑((a+b)/2) + ↑(clock*(a-b)/2) * Complex.I
def carrier (i : CubicSite) (s : ℝ) := (Stage2.history s 3).psi i 2
def overlap3 (i l : CubicSite) (s : ℝ) := star (carrier i s)*carrier l s

theorem atZero (i l : CubicSite) : overlap3 i l 0 = (Stage2.bath:ℂ) := by
  rw [overlap3,carrier,carrier,(Matter.bathMatter i 3).self_of_nhds,
    (Matter.bathMatter l 3).self_of_nhds,Matter.popZero,Matter.popZero]
  have e := Matter.beatZero i l
  unfold Matter.beat at e
  simp only [star_mul',star_pow,Complex.star_def,Complex.conj_ofReal] at *
  rw [mul_mul_mul_comm,← mul_pow,e,one_pow,one_mul,← sq,← Complex.ofReal_pow,
    Real.sq_sqrt Stage2.background_interior.1.le]

theorem directRate (i l : CubicSite) (hi : i ≠ 0) (hl : l ≠ 0) :
    HasDerivAt (overlap3 i l) (link (matterSlope i) (matterSlope l)) 0 := by
  have root (u : CubicSite) := (PulseResponse.densityRate u).sqrt
    (Matter.popPositive u).self_of_nhds.ne'
  have n := Real.sqrt_pos.mpr Stage2.background_interior.1
  have a : HasDerivAt (fun s => (overlap3 i l s).re)
      ((matterSlope i + matterSlope l)/2) 0 := by
    have dr := ((root i).mul (root l)).mul (Matter.beatRate i l hi hl 3).1
    simp only [Matter.beatZero,one_pow,Complex.one_re,mul_zero,add_zero,Pi.mul_apply,
      Matter.popZero,mul_one] at dr
    convert dr.congr_of_eventuallyEq (f₁:=fun s => (overlap3 i l s).re) ?_ using 1
    · field_simp
    · filter_upwards [Matter.bathMatter i 3,Matter.bathMatter l 3] with s u v
      simp only [overlap3,carrier,u,v,star_mul',star_pow,Complex.star_def,Complex.conj_ofReal,
        Matter.beat,mul_pow,Pi.mul_apply]
      simp [Complex.mul_re,Complex.mul_im]
      ring
  have b : HasDerivAt (fun s => (overlap3 i l s).im)
      (clock * (matterSlope i - matterSlope l)/2) 0 := by
    have dr := ((root i).mul (root l)).mul (Matter.beatRate i l hi hl 3).2
    simp only [Matter.beatZero,one_pow,Complex.one_im,mul_zero,zero_add,Pi.mul_apply,
      Matter.popZero,← sq,Real.sq_sqrt Stage2.background_interior.1.le] at dr
    have e : Stage2.bath * ((3:ℕ) * (-(Matter.H*Matter.g) *
        (Matter.dclock l-Matter.dclock i)/Matter.S)) =
        clock * (matterSlope i - matterSlope l)/2 := by
      simp only [matterSlope,ite_eq_right hi,ite_eq_right hl,mul_zero,zero_div,add_zero,
        P1,Matter.dclock,clock,PulsePhase.ratio,Matter.H,Matter.g]
      norm_num [Stage2.slope]
      field_simp
      ring
    rw [← e]
    apply dr.congr_of_eventuallyEq
    filter_upwards [Matter.bathMatter i 3,Matter.bathMatter l 3] with s u v
    simp only [overlap3,carrier,u,v,star_mul',star_pow,Complex.star_def,Complex.conj_ofReal,
      Matter.beat,mul_pow,Pi.mul_apply]
    simp [Complex.mul_re,Complex.mul_im]
    ring
  apply (a.ofReal_comp.add (b.ofReal_comp.mul_const Complex.I)).congr_of_eventuallyEq
  filter_upwards with s
  exact (Complex.re_add_im _).symm

theorem onAxis (j i : CubicSite) (h : depth j+3 ≤ depth i) {s : ℝ}
    (hb : Bath (Stage2.history s)) : (lit (setup j) s 3).psi i 2 = carrier i s := by
  have al (k : ℕ) (hk : depth j + 2*(k:ℤ) < depth i) :
      same (lit (setup j) s (k+1)) (Stage2.history s (k+1)) i :=
    (cone (show Stage1.FreelyEvolves Wave.tick (source exampleLaunch (Real.pi/3) (tandem j))
      from free _ _ _) hb.free k i).2 hk
  have f : Stage1.FreelyEvolves Wave.tick (lit (setup j) s) := launched _ _ _ _ _
  exact (Marker.axialUpdate f hb 1 i (al 0 (by omega)) (al 1 (by omega))).1

def longitudinal (j i : CubicSite) (s : ℝ) :=
  Dynamic.gain * ∑ d : C19Neighbor, (c19Weight d:ℂ) *
    ((overlap3 i (nb i d) s - Stage2.bath) * launchField j s 3 (nb i d) / 361)

def transverse (j i : CubicSite) (s : ℝ) :=
  let q := lit (setup j) s 3
  Dynamic.gain * ∑ d : C19Neighbor, (c19Weight d:ℂ) *
    (star (q.psi i 2) * q.chi (nb i d) 2 * q.psi (nb i d) 0 / 361)

theorem field (j i : CubicSite) (h : depth j+5 ≤ depth i) {s : ℝ}
    (hb : Bath (Stage2.history s)) :
    launchField j s 4 i = (PulseSlice.factor:ℂ)*PulseRecord.spring j i 2 s +
       longitudinal j i s - transverse j i s := by
  rw [PulseSlice.launch j i h hb]
  simp only [PulseSlice.area,PulseRecord.spring,longitudinal,transverse]
  rw [mul_left_comm,← mul_add,← mul_sub,← mul_sub,Finset.mul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply congrArg (Dynamic.gain * ·)
  apply Finset.sum_congr rfl
  intro d _
  let q := lit (setup j) s 3
  let l := nb i d
  have e : adj (q.psi i) (W q l) 0 =
      -star (q.psi i 2) * (q.chi l 0 * q.psi l 2 - q.chi l 2 * q.psi l 0) := by
    have v : q.psi i 1 = 0 := (PulseRegulation.planar j s 3 i).1
    simp [adj,W,wedge,v]
  have f : launchField j s 3 (nb i d) = q.chi l 0 := rfl
  dsimp only [q,l] at e f
  rw [e,f,overlap3,← onAxis j i (by omega) hb,← onAxis j _ (PulseWake.deepNeighbor h d) hb]
  unfold PulseSlice.factor
  push_cast
  ring

def slope (j i : CubicSite) :=
  Dynamic.gain * ∑ d : C19Neighbor, (c19Weight d:ℂ) *
    (link (matterSlope i) (matterSlope (nb i d)) * launchField j 0 3 (nb i d) /361)

theorem longRate (j i : CubicSite) (hi : depth i < 0) (far : depth j+6 < 0) :
    HasDerivAt (longitudinal j i) (slope j i) 0 := by
  have n (l : CubicSite) (h : depth l < 0) : l ≠ 0 := by
    intro e
    rw [e,show depth 0 = 0 by rfl] at h
    omega
  unfold longitudinal slope
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro d _
  by_cases t : nb i d = 0
  · have k : depth (nb i d) = 0 := by rw [t]; rfl
    have off (s : ℝ) : launchField j s 3 (nb i d) = 0 :=
      (PulseFront.outside j _ 2 s (by
        have := abs_nonneg (lateral (nb i d) - lateral j)
        norm_num [PulseFront.tip]; omega) 2 le_rfl).2
    simp only [off,mul_zero,zero_div]
    exact hasDerivAt_const _ _
  have r := ((directRate i (nb i d) (n _ (by omega)) t).sub_const (Stage2.bath:ℂ)).mul
    (OpticalReflection.response (setup j) 3 (nb i d))
  simp only [atZero,sub_self,zero_mul,add_zero] at r
  exact (r.div_const 361).const_mul _

def localRate (j i : CubicSite) :=
  Dynamic.gain * ∑ d : C19Neighbor, (c19Weight d:ℂ) *
    (link (half j i) (half j (nb i d)) * launchField j 0 3 (nb i d) /361)

theorem skewLong (j i : CubicSite) (h : depth i < 0) (far : depth j+6 < 0) :
    HasDerivAt (skewPart j (longitudinal j) i) (localRate j i) 0 := by
  have a := ((longRate j i h far).sub
    (longRate j (mirror (lateral j) i) (by rwa [sameDepth]) far)).div_const 2
  have e : localRate j i = (slope j i - slope j (mirror (lateral j) i))/2 := by
    let g (d : C19Neighbor) := (c19Weight d:ℂ) *
      (link (matterSlope (mirror (lateral j) i)) (matterSlope (nb (mirror (lateral j) i) d)) *
        launchField j 0 3 (nb (mirror (lateral j) i) d) /361)
    have r : ∑ d, g d = ∑ d, g (flipDir d) :=
      (Fintype.sum_equiv flipDir _ _ (fun _ => rfl)).symm
    unfold g at r
    rw [localRate,slope,slope,r,← mul_sub,← Finset.sum_sub_distrib,mul_div_assoc,Finset.sum_div]
    apply congrArg (Dynamic.gain * ·)
    apply Finset.sum_congr rfl
    intro d _
    have k : launchField j 0 3 (mirror (lateral j) (nb i d)) = launchField j 0 3 (nb i d) :=
      (PulseRegulation.symmetry j (nb i d)).2
    rw [keepWeight,← mirroredNeighbor,k]
    unfold link half
    push_cast
    ring
  rw [e]
  exact a

def phase (j i : CubicSite) := link ((3/2)*half j i) (half j (back i))
def z (j i : CubicSite) := launchField j 0 3 (back i)
def signal (j i : CubicSite) := Dynamic.gain * (phase j i * z j i /361)

theorem total (j i : CubicSite) (hi : depth i = depth j+5) :
    (∑ d : C19Neighbor, (c19Weight d:ℂ) * launchField j 0 3 (nb i d)) = (3/2:ℂ)*z j i := by
  have h := PulseRecord.matchSpring j i hi.ge
  rw [PulseRecord.spring,PulseSlice.ratio j i hi] at h
  have nz : Dynamic.gain ≠ 0 := by
    apply norm_pos_iff.mp
    rw [gainNorm]; norm_num
  rw [mul_left_cancel₀ nz h,z,PulseWake.aligned (by rw [retreat];omega : depth j+3 ≤ depth (back i))]
  push_cast
  ring

theorem twoTerms (j i : CubicSite) (hi : depth i = depth j+5) :
    localRate j i = signal j i := by
  have r : (∑ d : C19Neighbor, (c19Weight d:ℂ) * (link (half j i) 0 *
      launchField j 0 3 (nb i d) /361)) = link (half j i) 0 * ((3/2:ℂ)*z j i) /361 := by
    rw [← total j i hi,Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro d _
    ring
  have k : (∑ d : C19Neighbor, if d = 14 then
      link 0 (half j (back i)) * z j i /361 else 0) =
      link 0 (half j (back i)) * z j i /361 := by simp
  unfold localRate signal
  apply congrArg (Dynamic.gain * ·)
  have a : phase j i * z j i /361 =
      link (half j i) 0 * ((3/2:ℂ)*z j i) /361 + link 0 (half j (back i)) * z j i /361 := by
    unfold phase link
    push_cast
    ring
  rw [a,← r,← k,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : d = 14
  · subst d
    rw [ite_eq_left rfl]
    rw [show c19Weight 14 = 1 by norm_num [c19Weight]]
    unfold z back link
    push_cast
    ring
  · rw [ite_eq_right hd,add_zero]
    by_cases live : launchField j 0 3 (nb i d) = 0
    · simp [live]
    have m := PulseSlice.halfArm j i hi d hd live
    have l : lateral (nb i d) = lateral j := by
      unfold Flyby.offset arm at m
      have t : (lateral (nb i d) : ℝ) = lateral j := by linarith
      exact_mod_cast t
    rw [show half j (nb i d) = 0 by rw [PulseRegulation.half,fixedMirror l,sub_self,zero_div]]

def residual (j i : CubicSite) := deriv (skewPart j (transverse j) i) 0

theorem response (j i : CubicSite) (hi : depth i = depth j+5) (far : depth j+6 < 0) :
    odd j 4 i = (PulseSlice.factor:ℂ)*feed j i + signal j i - residual j i := by
  have a := skewLong j i (by omega) far
  rw [twoTerms j i hi] at a
  have k := (((PulseSlice.springRate j i hi.ge).const_mul (PulseSlice.factor:ℂ)).add a).sub
    (PulseSlice.response j i 4)
  have r : HasDerivAt (skewPart j (transverse j) i)
      ((PulseSlice.factor:ℂ)*feed j i + signal j i - odd j 4 i) 0 := by
    apply k.congr_of_eventuallyEq
    filter_upwards [environment] with s hs
    simp only [Pi.sub_apply,Pi.add_apply,PulseSlice.variation,skewPart,field j i hi.ge hs.1,
      field j (mirror (lateral j) i) (by rw [sameDepth,hi]) hs.1]
    ring
  rw [residual,r.deriv]
  ring

theorem clockBound : 0 ≤ clock ∧ clock ≤ 9/4 := by
  unfold clock
  constructor <;> linarith only [PulsePhase.size.1,PulsePhase.size.2]

theorem linkBound (a b : ℝ) (h : 0 ≤ a*b) :
    ‖link a b‖ ≤ 5/2 * |(link a b).re| := by
  have m : |a-b| ≤ |a+b| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs,sq_abs]
    nlinarith
  have f : |(link a b).im| ≤ 9/4 * |(link a b).re| := by
    simp only [link,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.I_re,
      Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
      mul_one,zero_add,add_zero,abs_div,abs_mul,abs_of_nonneg clockBound.1]
    norm_num
    linarith only [mul_le_mul clockBound.2 m (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 9/4)]
  apply le_of_sq_le_sq _ (by positivity)
  have u := pow_le_pow_left₀ (abs_nonneg _) f 2
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,mul_pow,sq_abs]
  rw [mul_pow,sq_abs,sq_abs] at u
  nlinarith only [u,sq_nonneg (link a b).re]

theorem sign (j i : CubicSite) (hj : 0 < lateral j) :
    arm (lateral j) i * (phase j i).re ≤ 0 ∧ ‖phase j i‖ ≤ 5/2 * |(phase j i).re| := by
  have a := PulseRegulation.weighted j i hj
  have b := PulseRegulation.weighted j (back i) hj
  rw [show arm (lateral j) (back i) = arm (lateral j) i by
    rw [arm,arm,PulseRegulation.backSide]] at b
  constructor
  · simp [phase,link]
    linarith only [a,b]
  · apply linkBound
    rcases lt_trichotomy (arm (lateral j) i) 0 with l|l|l
    · have p := nonneg_of_mul_nonpos_right a l
      have q := nonneg_of_mul_nonpos_right b l
      positivity
    · have r : lateral i = lateral j := by
        unfold arm at l
        exact_mod_cast sub_eq_zero.mp l
      rw [PulseRegulation.half,fixedMirror r,sub_self]
      simp
    · have p := nonpos_of_mul_nonpos_right a l
      have q := nonpos_of_mul_nonpos_right b l
      exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by norm_num) p) q

theorem pairProjection (x u : ℂ) :
    dotR x (Dynamic.gain * (u*x/361)) = (2/361) * (‖x‖^2 * u.re /361) := by
  rw [PulseSlice.dotGain,← Complex.normSq_eq_norm_sq]
  simp [dotR,Complex.mul_re,Complex.mul_im,Complex.normSq_apply,div_eq_mul_inv]
  ring

theorem alignment (j i : CubicSite) (hj : 0 < lateral j) :
    arm (lateral j) i * dotR (z j i) (signal j i) ≤ 0 ∧
    ‖z j i‖ * ‖signal j i‖ ≤ 5/2 * |dotR (z j i) (signal j i)| := by
  obtain ⟨a,b⟩ := sign j i hj
  unfold signal
  rw [pairProjection]
  constructor
  · linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ‖z j i‖) a]
  · rw [norm_mul,gainNorm,norm_div,norm_mul,abs_mul,abs_div,abs_div,abs_mul,abs_of_nonneg (sq_nonneg ‖z j i‖)]
    norm_num
    linarith only [mul_le_mul_of_nonneg_right b (sq_nonneg ‖z j i‖)]

theorem shape (j i : CubicSite) (hi : depth i = depth j+5) :
    Dynamic.gain * ((PulseWake.totalShape j i:ℂ) * launchGain j) =
      ((3/361:ℝ):ℂ)*z j i := by
  rw [PulseSlice.ratio j i hi,z,PulseWake.aligned (by rw [retreat];omega : depth j+3 ≤ depth (back i))]
  unfold Dynamic.gain Wave.tick ApprovedLight.step
  push_cast
  ring

def along (j i : CubicSite) := arm (lateral j) i * dotR (z j i) (signal j i)
def seen (j i : CubicSite) := arm (lateral j) i * dotR (launchField j 0 4 i) (signal j i)

theorem transfer (j i : CubicSite) (hj : 0 < lateral j) (hi : depth i = depth j+5) :
    (701/361)*(3/361)*along j i ≤ seen j i ∧
    seen j i ≤ (21/361)*(3/361)*along j i := by
  have b := PulseWake.areaCap (j:=j) (i:=i) hi.ge
  rw [shape j i hi,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ)<3/361)] at b
  have p : |dotR (PulseWake.areaTerm j i) (signal j i)| ≤
      ‖PulseWake.areaTerm j i‖ * ‖signal j i‖ := by
    simpa only [dotR,norm_mul,norm_star] using
      Complex.abs_re_le_norm (PulseWake.areaTerm j i*star (signal j i))
  have a := alignment j i hj
  have c : |dotR (PulseWake.areaTerm j i) (signal j i)| ≤
      (340/361)*(3/361)*|dotR (z j i) (signal j i)| := by
    linarith only [p,mul_le_mul_of_nonneg_right b (norm_nonneg (signal j i)),a.2]
  have d := mul_le_mul_of_nonneg_left c (abs_nonneg (arm (lateral j) i))
  rw [← abs_mul,mul_left_comm,← abs_mul,abs_of_nonpos a.1] at d
  have e (u v w : ℂ) : dotR (u-v) w = dotR u w - dotR v w := by
    simp only [dotR,sub_mul,Complex.sub_re]
  unfold seen along
  rw [PulseWake.splitForce j i hi.ge,shape j i hi,e,PulseWake.scale]
  constructor <;> linarith only [(abs_le.mp d).1,(abs_le.mp d).2]

theorem mixRow (j i : CubicSite) (hi : depth i = depth j+5) (v : CubicSite → ℂ) :
    (∑ d, if depth j+5 ≤ depth i ∧ depth (nb i d) < depth j+5 then
        Flyby.offset (lateral j) i d * PulseSlice.mixBond j v i d else 0) =
      (5/4) * (arm (lateral j) i * dotR (z j i) (v i)) := by
  have a := PulseRecord.incoming j i 2 0 (depth j+5) (by norm_num [PulseFront.tip]) (v i)
  rw [PulseRecord.entering,Finset.sum_filter,PulseRecord.matchSpring j i hi.ge,shape j i hi,
    PulseWake.scale] at a
  have t : (∑ d : C19Neighbor, if depth (nb i d) < depth j+5 then
        c19Weight d * dotR (launchField j 0 3 (nb i d)) (v i) else 0) =
        (3/2) * dotR (z j i) (v i) := by
    linarith only [a]
  have k : (∑ d : C19Neighbor, if d = 14 then
      arm (lateral j) i /2 * dotR (z j i) (v i) else 0) =
      arm (lateral j) i /2 * dotR (z j i) (v i) := by simp
  have r : 5/4 * (arm (lateral j) i * dotR (z j i) (v i)) =
      arm (lateral j) i /2 * (3/2 * dotR (z j i) (v i)) +
      arm (lateral j) i /2 * dotR (z j i) (v i) := by ring
  rw [r,← t,← k,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  simp only [hi.ge,true_and,PulseSlice.mixBond]
  by_cases hd : d = 14
  · subst d
    have b : depth (nb i 14) < depth j+5 := by change depth (back i) < _; rw [retreat]; omega
    simp only [b,ite_true,PulseSlice.atBack,show c19Weight 14 = 1 by norm_num [c19Weight]]
    unfold z back
    ring
  · rw [ite_eq_right hd]
    by_cases live : launchField j 0 3 (nb i d) = 0
    · simp [live,dotR]
    · rw [PulseSlice.halfArm j i hi d hd live]
      split <;> ring

theorem mixArea (j : CubicSite) :
    PulseSlice.mix j (areaRate j) = 5/4 * PulseSlice.layer j (depth j+5)
      (fun i => dotR (z j i) (areaRate j i)) := by
  unfold PulseSlice.mix PulseWake.moment Flyby.plane PulseSlice.layer
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  split
  · next h => exact mixRow j i h _
  · next h =>
    rcases lt_or_gt_of_ne h with l|g
    · simp [not_le.mpr l]
    · have a := PulseSlice.rateLaw j i g.le
      rw [PulseSlice.feedZero j i (by omega),show odd j 4 i = 0 from
        PulsePhase.axialZero j i 3 (by norm_num [PulseFront.tip]; omega)] at a
      have b : areaRate j i = 0 := by simpa using a.symm
      simp [PulseSlice.mixBond,b,dotR]

def incident (j : CubicSite) (v : CubicSite → ℂ) :=
  PulseSlice.layer j (depth j+5) (fun i => dotR (z j i) (v i))

def received (j : CubicSite) (v : CubicSite → ℂ) :=
  PulseSlice.layer j (depth j+5) (fun i => dotR (launchField j 0 4 i) (v i))

theorem signs (j : CubicSite) (hj : 0 < lateral j) :
    incident j (signal j) ≤ 0 ∧
    (701/361)*(3/361)*incident j (signal j) ≤ received j (signal j) ∧
    received j (signal j) ≤ (21/361)*(3/361)*incident j (signal j) := by
  unfold incident received PulseSlice.layer
  rw [Finset.mul_sum,Finset.mul_sum]
  refine ⟨Finset.sum_nonpos ?_,Finset.sum_le_sum ?_,Finset.sum_le_sum ?_⟩
  · intro i _
    split
    · exact (alignment j i hj).1
    · exact le_rfl
  · intro i _
    split
    · next h => exact (transfer j i hj h).1
    · simp
  · intro i _
    split
    · next h => exact (transfer j i hj h).2
    · simp

theorem backUpper (j i : CubicSite) (hj : 0 < lateral j) (h : depth i < 0)
    (l : lateral i < lateral j) : half j (back i) ≤ 25 * half j i := by
  have e := PulseRegulation.greenStep hj l 14
  rw [show c19Weight 14 = 1 by norm_num [c19Weight],one_mul] at e
  rw [PulseRegulation.halfGreen j i h,PulseRegulation.halfGreen j _ (by rw [retreat];omega),
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left e (by norm_num [Stage2.slope])

theorem backLimit (j i : CubicSite) (hj : 0 < lateral j) (h : depth i < 0) :
    25 * (arm (lateral j) i * half j i) ≤ arm (lateral j) i * half j (back i) := by
  rw [mul_left_comm (25:ℝ)]
  rcases lt_trichotomy (lateral i) (lateral j) with l|l|l
  · exact mul_le_mul_of_nonpos_left (backUpper j i hj h l)
      (sub_nonpos.mpr (by exact_mod_cast l.le))
  · simp [arm,l]
  · have a : lateral (mirror (lateral j) i) < lateral j := by
      simp [lateral,mirror] at l ⊢; omega
    have b := backUpper j _ hj (by rwa [sameDepth]) a
    have k : mirror (lateral j) (back i) = back (mirror (lateral j) i) :=
      mirroredNeighbor (lateral j) i 14
    rw [← k,half,half,twice,twice] at b
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (by exact_mod_cast l.le))
    unfold half
    linarith

theorem localFloor (j i : CubicSite) (hj : 0 < lateral j) (hi : depth i = depth j+5)
    (far : depth j+6 < 0) :
    along j i ≤ (4/(27*361)) *
      (arm (lateral j) i * dotR (z j i) (odd j 3 (back i))) := by
  have lo : depth (back i) = depth j+3 := by rw [retreat,hi];omega
  have k := PulseRegulation.priorExact j (back i) lo
  have d : 4*PulseSlice.factor*361*dotR (z j i) (odd j 3 (back i)) =
      ‖z j i‖^2 * (2*half j (back i) + half j (back (back i))) := by
    rw [← Complex.normSq_eq_norm_sq]
    exact k
  have g := backLimit j (back i) hj (by omega)
  have t := PulseRegulation.weighted j (back i) hj
  have m := PulseRegulation.weighted j (back (back i)) hj
  have u (l : CubicSite) : arm (lateral j) (back l) = arm (lateral j) l := by
    rw [arm,arm,PulseRegulation.backSide]
  rw [u] at g t
  rw [u,u] at m
  have w := PulseRegulation.weighted j i hj
  have n := sq_nonneg ‖z j i‖
  have e := congrArg (fun x : ℝ => arm (lateral j) i * x) d
  have p : arm (lateral j) i * dotR (z j i) (odd j 3 (back i)) ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (show 0 < PulseSlice.factor by
      linarith only [PulseRegulation.factorBounds.1])
    linarith only [e,mul_nonpos_of_nonneg_of_nonpos n t,mul_nonpos_of_nonneg_of_nonpos n m]
  unfold along signal
  rw [pairProjection,show (phase j i).re = ((3/2)*half j i + half j (back i))/2 by simp [phase,link]]
  linarith only [e,mul_le_mul_of_nonneg_left g n,mul_nonpos_of_nonneg_of_nonpos n w,
    mul_le_mul_of_nonpos_right PulseRegulation.factorBounds.1 p]

theorem strict (j : CubicSite) (hj : 0 < lateral j) (far : depth j+6 < 0) :
    incident j (signal j) ≤ (4/(27*361))*old j ∧
    incident j (signal j) < 0 ∧ received j (signal j) < 0 := by
  have b : incident j (signal j) ≤ (4/(27*361))*old j := by
    rw [PulseSlice.oldLayer]
    unfold incident PulseSlice.layer
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    split
    · next h => exact localFloor j i hj h far
    · simp
  have n := b.trans_lt (mul_neg_of_pos_of_neg (by norm_num) (PulseSlice.firstNeg j hj))
  exact ⟨b,n,(signs j hj).2.2.trans_lt (mul_neg_of_pos_of_neg (by norm_num) n)⟩

/-- Contributions of the axial overlap to the two different projections. -/
def sourceIn (j : CubicSite) :=
  (PulseSlice.factor-1)*(2/361)*old j + incident j (signal j)
def sourceOut (j : CubicSite) :=
  (PulseSlice.factor-1)*(2/361)*inside j + received j (signal j)

theorem projSplit (j : CubicSite) (far : depth j+6 < 0) (x : CubicSite → ℂ) :
    PulseSlice.layer j (depth j+5) (fun i => dotR (x i) (areaRate j i)) =
      PulseSlice.layer j (depth j+5) (fun i => dotR (x i) (residual j i)) -
      ((PulseSlice.factor-1)*(2/361) * PulseSlice.layer j (depth j+5)
        (fun i => dotR (x i) (odd j 3 (back i))) +
        PulseSlice.layer j (depth j+5) (fun i => dotR (x i) (signal j i))) := by
  unfold PulseSlice.layer
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split
  · next h =>
    have a : areaRate j i = feed j i - odd j 4 i := by
      rw [PulseSlice.rateLaw j i h.ge]; ring
    have e (u v t w : ℂ) (f : ℝ) : dotR u (v - ((f:ℂ)*v + t - w)) =
        dotR u w - ((f-1)*dotR u v + dotR u t) := by
      simp [dotR,Complex.mul_re,Complex.mul_im]
      ring
    dsimp only
    rw [a,response j i h far,e,PulseSlice.feed,PulseSlice.dotGain]
    ring
  · ring

theorem mixSplit (j : CubicSite) (far : depth j+6 < 0) :
    PulseSlice.mix j (areaRate j) = 5/4 * (incident j (residual j) - sourceIn j) := by
  rw [mixArea,projSplit j far (z j),sourceIn,PulseSlice.oldLayer]
  rfl

theorem lossSplit (j : CubicSite) (far : depth j+6 < 0) :
    PulseSlice.loss j = received j (residual j) - sourceOut j := by
  rw [PulseSlice.loss,projSplit j far (launchField j 0 4),sourceOut,PulseSlice.interior]
  rfl

theorem sourceBounds (j : CubicSite) (hj : 0 < lateral j) (far : depth j+6 < 0) :
    sourceIn j < 0 ∧ (2103/130321)*sourceIn j ≤ sourceOut j ∧
    sourceOut j ≤ (63/130321)*sourceIn j := by
  have n := PulseSlice.firstNeg j hj
  obtain ⟨l,u⟩ := PulseSlice.rangeBound j hj far
  rw [le_div_iff_of_neg n] at l
  rw [div_le_iff_of_neg n] at u
  obtain ⟨_,a,b⟩ := signs j hj
  have f := sub_nonneg.mpr PulseRegulation.factorBounds.1
  have p := mul_nonpos_of_nonneg_of_nonpos f n.le
  have q := mul_le_mul_of_nonneg_left l f
  have r := mul_le_mul_of_nonneg_left u f
  unfold sourceIn sourceOut
  refine ⟨?_,?_,?_⟩ <;> linarith only [a,b,p,q,r,(strict j hj far).2.1]

def nearPart (j : CubicSite) :=
  PulseRegulation.nearPart j + (5/4*sourceIn j - 9*sourceOut j)
def farPart (j : CubicSite) := PulseRegulation.farPart j + 9*sourceOut j

theorem strengthens (j : CubicSite) (hj : 0 < lateral j) (far : depth j+6 < 0) :
    nearPart j < PulseRegulation.nearPart j ∧ farPart j < PulseRegulation.farPart j ∧
    nearPart j < 0 ∧ farPart j < 0 := by
  obtain ⟨n,a,b⟩ := sourceBounds j hj far
  obtain ⟨_,u,v⟩ := PulseRegulation.inward j hj far
  unfold nearPart farPart
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [n,a,b,u,v]

def balance (j : CubicSite) (r : ℝ) := nearPart j - r * farPart j
def priorBalance (j : CubicSite) (r : ℝ) :=
  PulseRegulation.nearPart j - r * PulseRegulation.farPart j

theorem comparison (j : CubicSite) (hj : 0 < lateral j) (far : depth j+6 < 0) (r : ℝ) :
    (r ≤ 7 → balance j r < priorBalance j r) ∧
    (2873 ≤ r → priorBalance j r < balance j r) := by
  obtain ⟨n,a,b⟩ := sourceBounds j hj far
  have t : sourceOut j < 0 := by linarith
  unfold balance priorBalance nearPart farPart
  constructor <;> intro h <;> linarith only [n,a,b,mul_le_mul_of_nonpos_right h t.le]

def remainder (j : CubicSite) :=
  PulseRegulation.bondsLayer j + (9-forwardRatio j) * PulseSlice.band j 4 -
    5/4*incident j (residual j) + 9*(1+forwardRatio j)*received j (residual j)

theorem direction (j : CubicSite) (far : depth j+6 < 0) (ω : ℝ) :
    Joint.slopeAt (PulseTail.tandemShot j 3) ω (PulseRecord.span j) < 0 ↔
      -balance j (forwardRatio j) < remainder j := by
  rw [PulseRegulation.direction,PulseRegulation.remainder,mixSplit j far,lossSplit j far]
  unfold balance nearPart farPart remainder
  rw [PulseSlice.middle]
  constructor <;> intro h <;> linarith only [h]

/-- Complete detector numerators, with their own unresolved terms. -/
def nearRest (j : CubicSite) :=
  PulseRegulation.bondsLayer j + 9 * PulseSlice.band j 4 -
  5/4 * incident j (residual j) + 9 * received j (residual j)

def farRest (j : CubicSite) := PulseSlice.band j 4 - 9 * received j (residual j)

theorem records (j : CubicSite) (far : depth j+6 < 0) :
    PulseRecord.known j + PulseWake.moment j 3 (PulseRecord.current j 2) =
      nearPart j + nearRest j ∧
    PulseRecord.upperGap j = farPart j + farRest j := by
  rw [PulseSlice.innerFeed,PulseSlice.outerFeed,PulseRegulation.splitLayer,
    mixSplit j far,lossSplit j far]
  unfold nearPart farPart nearRest farRest PulseRegulation.nearPart PulseRegulation.farPart
  constructor <;> ring

theorem remainderExact (j : CubicSite) :
    remainder j = nearRest j - forwardRatio j * farRest j := by
  unfold remainder nearRest farRest
  ring

theorem requirement (j : CubicSite) (hj : 0 < lateral j) (far : depth j+6 < 0) (ω : ℝ)
    (r : forwardRatio j ≤ 7)
    (turn : Joint.slopeAt (PulseTail.tandemShot j 3) ω (PulseRecord.span j) < 0) :
    0.008 * (-old j) < remainder j := by
  have k := (direction j far ω).mp turn
  have b := (comparison j hj far _).1 r
  have n := PulseSlice.firstNeg j hj
  have t := mul_le_mul_of_nonpos_right r (PulseRegulation.inward j hj far).2.2.le
  unfold priorBalance at b
  unfold PulseRegulation.nearPart PulseRegulation.farPart at b t
  have u := (PulseSlice.rangeBound j hj far).1
  rw [le_div_iff_of_neg n] at u
  linarith only [k,b,u,n,t,(PulseRegulation.layerBounds j hj far).2]

end LightDeflection.PulseOverlap
