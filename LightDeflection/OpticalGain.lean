import LightDeflection.ClockBend
import LightDeflection.PathOrder
noncomputable section
namespace LightDeflection.OpticalGain
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
set_option maxHeartbeats 1600000

variable {j i : CubicSite}

def tap (j i : CubicSite) (d : C19Neighbor) : ℝ :=
  rayWeight j (nb i d) * (if depth j < depth (nb i d) then Stage2.bath / 361 else 0)

theorem contact (h : depth j + 2 ≤ depth i) (side : lateral i ≠ lateral j)
    (d : C19Neighbor) :
    SharedShear.coupling (lit (setup j) 0 2) i (nb i d) 0 =
    (gain * tipAmp j) * (tap j i d:ℂ) := by
  have hb := environment.self_of_nhds.1
  have lo : depth j ≤ depth (nb i d) := by
    rw [stepDepth]; have := (LightDeflection.Dynamic.bounds d).1; omega
  have n : nb i d ≠ j := by
    intro e
    have r := congrArg depth e
    rw [stepDepth] at r
    have t14 : d = 14 := by
      by_contra nh
      have := (LightDeflection.Dynamic.bounds d).2.2 nh
      omega
    have y := congrArg lateral e
    rw [lateralStep,t14,show Dynamic.skew 14 = 0 by rfl,add_zero] at y
    exact side y
  obtain ⟨_,v,w⟩ := layerMatter (j:=j) hb i (by omega)
  obtain ⟨u,_,w'⟩ := layerMatter (j:=j) hb _ lo
  have amp : (lit (setup j) 0 2).chi (nb i d) 0 = _ := firstLayer j 0 _ lo n
  have a : star (matter2 i 0) * matter2 i 0 = (Stage2.bath:ℂ) := by
    rw [← (baseline i).1]
    apply Complex.ext <;> simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
    ring
  have q : SharedShear.coupling (lit (setup j) 0 2) i (nb i d) 0 =
      (lit (setup j) 0 2).chi (nb i d) 0 *
      (star ((lit (setup j) 0 2).psi i 2) * (lit (setup j) 0 2).psi (nb i d) 2) / 361 := by
    simp [SharedShear.coupling,W,adj,wedge,v,u]
    ring
  rw [q,w,w',amp,show bathAt j i 0 = matter2 i 0 from ite_eq_left (by omega)]
  by_cases e : depth j < depth (nb i d)
  · simp only [tap,bathAt,ite_eq_left e,sameMatter (nb i d) i,a]
    push_cast
    ring
  · simp [tap,bathAt,e]

def twistSum (j i : CubicSite) (p : ClockBend.Profile) :=
  ∑ d : C19Neighbor, 2 * c19Weight d * (p (nb i d) - p i) * tap j i d

theorem quadrature (h : depth j + 2 ≤ depth i) (side : lateral i ≠ lateral j)
    (p : ClockBend.Profile) :
    ClockBend.drive (setup j) p 1 i = Complex.I * launchGain j * twistSum j i p := by
  simp only [ClockBend.drive,bonds,sub_self,mul_zero,zero_mul,sub_zero,contact h side,
    twistSum,Complex.ofReal_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  unfold launchGain gain
  push_cast
  ring

def intensity (j i : CubicSite) (F : Modes.Field) :=
  2 * dotR (launchField j 0 3 i) (twiceSummed F 3 i)

theorem zeroPhase (h : depth j + 2 ≤ depth i) (side : lateral i ≠ lateral j)
    (p : ClockBend.Profile) :
    intensity j i (ClockBend.drive (setup j) p) = 0 := by
  have z : ClockBend.drive (setup j) p 0 i = 0 := by
    have w (l : CubicSite) : W (lit (setup j) 0 1) l = 0 :=
      congrFun (initial exampleLaunch (Real.pi/3) (tandemTip j) 0).flat l
    simp [ClockBend.drive,bonds,SharedShear.coupling,w,adj]
  have hz (x y : ℂ) (t : ℝ) (hy : y.im = 0) :
      dotR (x*y) (Complex.I*x*t) = 0 := by
    simp [dotR,Complex.mul_re,Complex.mul_im,hy]
    ring
  rw [intensity,thirdLayer environment.self_of_nhds.1 h side]
  norm_num [twiceSummed,Finset.sum_range_succ,z,quadrature h side]
  exact hz _ _ _ (startPaths j i).2

theorem measured (h : depth j + 2 ≤ depth i) (side : lateral i ≠ lateral j) :
    intensity j i (OpticalReflection.sensitivity (setup j)) = powerRate j i :=
  (squaredResponse (OpticalReflection.response (setup j) 3 i)).unique
    (powerDifferential j i h side)

theorem add (j i : CubicSite) (F G : Modes.Field) :
    intensity j i (F+G) = intensity j i F + intensity j i G := by
  simp only [intensity,twiceSummed,Pi.add_apply,Finset.sum_add_distrib]
  simp [dotR,Complex.mul_re]
  ring

theorem fromRemainder (h : depth j + 2 ≤ depth i) (side : lateral i ≠ lateral j) :
    intensity j i (SharedShear.leftOver (setup j)) = powerRate j i := by
  have k := measured h side
  rw [SharedShear.actual,add,← ClockBend.native,zeroPhase h side,zero_add] at k
  exact k

theorem strict (hj : 0 < lateral j) :
    let a := innerHit j
    let b := mirror (lateral j) a
    let r := SharedShear.leftOver (setup j)
    let f := SharedShear.phase (setup j)
    intensity j a f = 0 ∧ intensity j b f = 0 ∧
    intensity j b r < intensity j a r := by
  obtain ⟨x,y⟩ := innerHitPos j
  have t : lateral (mirror (lateral j) (innerHit j)) = lateral j + 1 := by
    simp [lateral,mirror] at y ⊢
    omega
  have h : depth j + 2 ≤ depth (innerHit j) := by omega
  have v : depth j + 2 ≤ depth (mirror (lateral j) (innerHit j)) := by rwa [sameDepth]
  have a : lateral (innerHit j) ≠ lateral j := by omega
  have b : lateral (mirror (lateral j) (innerHit j)) ≠ lateral j := by omega
  dsimp only
  rw [← ClockBend.native,zeroPhase h a,zeroPhase v b,fromRemainder h a,fromRemainder v b]
  exact ⟨rfl,rfl,powerStrict hj⟩


/-- Each clock difference enters the recorded optical response through
the signed out-of-phase part of the area coupling. -/
def weightAt (x : Joint.Shot) (i l : CubicSite) (n : ℕ) :=
  Accumulated.weight (Accumulated.trace (OpticalReflection.wave x.j 0) i)
    (Accumulated.trace (OpticalReflection.wave x.j 0) l) x.N n

def coefficient (x : Joint.Shot) (i l : CubicSite) (n : ℕ) (d : C19Neighbor) :=
  let c := SharedShear.coupling (lit x.j 0 (n+1)) i (nb i d) 0
  (n+1:ℝ) * 2 * Wave.tick^2 * c19Weight d * (weightAt x i l n * star c).im

def recorded (x : Joint.Shot) (p : ClockBend.Profile) (i l : CubicSite) :=
  let a := ClockBend.skew x.b p
  ∑ n ∈ Finset.range x.N, ∑ d : C19Neighbor,
    (a (nb i d) - a i) * coefficient x i l n d

theorem linkGain (x : Joint.Shot) (p : ClockBend.Profile) (i l : CubicSite) :
    Accumulated.action (OpticalReflection.wave x.j 0)
      (oddPart x.b (ClockBend.drive x.j p)) x.N i l = recorded x p i l := by
  rw [ClockBend.antisymmetric]
  unfold Accumulated.action recorded
  apply Finset.sum_congr rfl
  intro n _
  change dotR (weightAt x i l n) _ = _
  have t (z : ℂ) (v : C19Neighbor → ℂ) :
      dotR z (∑ d, v d) = ∑ d, dotR z (v d) := by
    simp [dotR,Finset.mul_sum,Complex.re_sum]
  simp only [ClockBend.drive,bonds,sub_self,mul_zero,zero_mul,sub_zero,Finset.mul_sum,t]
  apply Finset.sum_congr rfl
  intro d _
  simp [coefficient,dotR,Complex.mul_re,Complex.mul_im,sq]
  ring

theorem atCut (x : Joint.Shot) (p : ClockBend.Profile) (t : ℤ) :
    SharedShear.screenAt x (ClockBend.drive x.j p) t =
      Flyby.plane (OpticalReflection.screen x) t (offset x.b)
        (fun i d => c19Weight d *
          ((recorded x p i (nb i d) - recorded x p (nb i d) i)/2)) /
        Carrier.net x.j 0 x.N t mass := by
  unfold SharedShear.screenAt Accumulated.accumulated
  simp only [linkGain]

end LightDeflection.OpticalGain
