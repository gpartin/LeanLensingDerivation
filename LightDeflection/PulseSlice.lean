import LightDeflection.PulseRecord
import LightDeflection.GateStorage
import LightDeflection.SliceCancellation
import LightDeflection.DepthFlux
noncomputable section
namespace LightDeflection.PulseSlice
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.Joint
open LightDeflection.PulseTail (tandemShot)
open LightDeflection.PulseFront (screen reading tip power)
open LightDeflection.PulseWake (odd)
set_option maxHeartbeats 800000

def planeSum (j : CubicSite) (N : ℕ) (t : ℤ) (p : CubicSite → ℝ) :=
  ∑ i ∈ screen j N, if depth i = t then arm (lateral j) i * p i else 0

def rowSum (j : CubicSite) (N : ℕ) (t : ℤ) (q : Flyby.Bond) :=
  Flyby.plane (screen j N) t (Flyby.offset (lateral j)) q

def layer (j : CubicSite) (t : ℤ) (p : CubicSite → ℝ) :=
  ∑ i ∈ screen j 3, if depth i = t then arm (lateral j) i * p i else 0

def cut (j : CubicSite) (t : ℤ) (q : Flyby.Bond) :=
  Flyby.plane (screen j 3) t (Flyby.offset (lateral j)) q

def upstream (p : CubicSite → ℝ) : Flyby.Bond := fun i d => c19Weight d * p (nb i d)
def downstreamSite (p : CubicSite → ℝ) : Flyby.Bond := fun i d => c19Weight d * p i

theorem offsetSum (i : CubicSite) (b : ℤ) (r : ℝ) (f : ℤ → ℝ) :
    (∑ d : C19Neighbor, Flyby.offset b i d * (c19Weight d * r) * f (depth (nb i d))) =
      arm b i * r * (6*f (depth i) + 8*(f (depth i-1)+f (depth i+1)) +
      f (depth i-2) + f (depth i+2)) := by
  have sym (d : C19Neighbor) : depth (nb i (flipDir d)) = depth (nb i d) := by
    rw [stepDepth,stepDepth,← rise,← rise]
    rw [(show ∀ e, rise (flipDir e) = rise e by decide) d]
  have z := flipSum (fun d => f (depth (nb i d))) (fun d => by rw [sym])
  rw [← Receiver.layerSum,← sub_zero (arm b i * r * _),← mul_zero (2*r),← z,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  rw [Flyby.offset,signedWeight,Dynamic.armStep b i d]
  ring

def contrast (j i : CubicSite) := dotR (launchField j 0 4 i) (odd j 4 i)

theorem contrastOff (j i : CubicSite) (h : i ∉ reach (tandem j) 3) :
    contrast j i = 0 := by
  have z : launchField j 0 4 i = 0 :=
    (Carrier.silent (setup j) 0 (N:=3) h 3 le_rfl).2
  simp [contrast,z,dotR]

private theorem incomingWeights (i : CubicSite) (t b : ℤ) (r : ℝ) :
    (∑ d, if t ≤ depth (nb i d) ∧ depth i < t then
      Flyby.offset b i d * (c19Weight d * r) else 0) =
    (if depth i = t-2 then arm b i * r else 0) +
    9 * (if depth i = t-1 then arm b i * r else 0) := by
  let f := fun z : ℤ => if t ≤ z ∧ depth i < t then (1:ℝ) else 0
  have q := offsetSum i b r f
  simp only [f,mul_ite,mul_one,mul_zero] at q
  rw [q]
  split_ifs <;> first | omega | ring

private theorem outgoingWeights (i : CubicSite) (t b : ℤ) (r : ℝ) :
    (∑ d, if t ≤ depth i ∧ depth (nb i d) < t then
      Flyby.offset b i d * (c19Weight d * r) else 0) =
    9 * (if depth i = t then arm b i * r else 0) +
    (if depth i = t+1 then arm b i * r else 0) := by
  let f := fun z : ℤ => if t ≤ depth i ∧ z < t then (1:ℝ) else 0
  have q := offsetSum i b r f
  simp only [f,mul_ite,mul_one,mul_zero] at q
  rw [q]
  split_ifs <;> first | omega | ring

theorem below (j : CubicSite) (N : ℕ) (t : ℤ) (u : CubicSite → ℝ)
    (off : ∀ i, i ∉ reach (tandem j) N → u i = 0) :
    rowSum j N t (upstream u) =
      planeSum j N (t-2) u + 9 * planeSum j N (t-1) u := by
  let f : Flyby.Bond := fun i d => if t ≤ depth i ∧ depth (nb i d) < t then
      Flyby.offset (lateral j) i d * (c19Weight d * u (nb i d)) else 0
  have a (i d) (h : nb i d ∉ screen j N) : f i d = 0 := by
    have z : nb i d ∉ reach (tandem j) N := fun p => h (reachMono _ (Nat.le_succ _) p)
    simp [f,off _ z]
  have b (i d) (h : i ∉ screen j N) : f i d = 0 := by
    have z : nb i d ∉ reach (tandem j) N := around h d
    simp [f,off _ z]
  change (∑ i ∈ screen j N, ∑ d, f i d) = _
  rw [reverseWhole _ _ a b,planeSum,planeSum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [f,reverseSite,evenOffset _ _ _,weightBack]
  exact incomingWeights _ _ _ _

theorem sumBelow (j : CubicSite) (t : ℤ) (u : CubicSite → ℝ)
    (off : ∀ i, i ∉ reach (tandem j) 3 → u i = 0) :
    cut j t (upstream u) = layer j (t-2) u + 9 * layer j (t-1) u :=
  below j 3 t u off

theorem fromBelow (j : CubicSite) (t : ℤ) :
    cut j t (upstream (contrast j)) =
      layer j (t-2) (contrast j) + 9 * layer j (t-1) (contrast j) :=
  sumBelow j t _ (contrastOff j)

theorem above (j : CubicSite) (N : ℕ) (t : ℤ) (p : CubicSite → ℝ) :
    rowSum j N t (downstreamSite p) =
      9 * planeSum j N t p + planeSum j N (t+1) p := by
  unfold rowSum Flyby.plane downstreamSite planeSum
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => outgoingWeights _ _ _ _)

theorem fromAbove (j : CubicSite) (t : ℤ) (p : CubicSite → ℝ) :
    cut j t (downstreamSite p) =
      9 * layer j t p + layer j (t+1) p := above j 3 t p

def band (j : CubicSite) (k : ℤ) := layer j (depth j+k) (contrast j)

theorem sixth (j : CubicSite) : band j 6 = 0 := by
  unfold band layer
  apply Finset.sum_eq_zero
  intro i _
  split
  · next h =>
    have e := PulsePhase.axialZero j i 3 (by norm_num [tip]; omega)
    simp [contrast,e,dotR]
  · rfl

theorem upper (j : CubicSite) : PulseRecord.upperGap j = band j 4 + 9 * band j 5 := by
  have e : (fun i d => c19Weight d * (PulseFront.gap j 3 (nb i d)/4)) =
      upstream (contrast j) := by
    funext i d
    have p : PulseFront.gap j 3 (nb i d) = 4 * contrast j (nb i d) := rfl
    rw [p,upstream]; ring
  unfold PulseRecord.upperGap PulseFront.lastPlane
  rw [e]
  change cut j (depth j+6) _ = _
  rw [fromBelow,show depth j+6-2 = depth j+4 by omega,show depth j+6-1 = depth j+5 by omega]
  rfl

def mixBond (j : CubicSite) (v : CubicSite → ℂ) : Flyby.Bond := fun i d =>
  c19Weight d * dotR (launchField j 0 3 (nb i d)) (v i)

def mix (j : CubicSite) (v : CubicSite → ℂ) := PulseWake.moment j 3 (mixBond j v)

theorem lower (j : CubicSite) :
    PulseWake.moment j 3 (PulseRecord.current j 2) =
      mix j (odd j 4) + (band j 3 + 9 * band j 4) - 9 * band j 5 := by
  have e : PulseWake.moment j 3 (PulseRecord.current j 2) =
      mix j (odd j 4) + cut j (depth j+5) (upstream (contrast j)) -
      cut j (depth j+5) (downstreamSite (contrast j)) := by
    unfold mix PulseWake.moment cut Flyby.plane
    rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    split
    · simp only [PulseRecord.current,mixBond,contrast,upstream,downstreamSite,
        dotR,sub_mul,Complex.sub_re]
      ring
    · simp
  rw [e,fromBelow,fromAbove,show depth j+5-2 = depth j+3 by omega,
    show depth j+5-1 = depth j+4 by omega,show depth j+5+1 = depth j+6 by omega]
  have z : layer j (depth j+6) (contrast j) = 0 := sixth j
  rw [z,add_zero]
  rfl

def old (j : CubicSite) := PulseWake.moment j 3 (PulseRecord.previous j 2)
def inside (j : CubicSite) := PulseWake.moment j 3 (PulseTail.partialBond (tandemShot j 3) 3)
def springs (j : CubicSite) := PulseWake.moment j 3 (PulseWake.springBond j)

theorem atBack (i : CubicSite) (b : ℤ) : Flyby.offset b i 14 = arm b i := by
  rw [Flyby.offset,arm,arm,lateralStep,show skew 14 = 0 by rfl,add_zero]
  ring

theorem noSide (j i : CubicSite) (h : depth j+5 ≤ depth i)
    (d : C19Neighbor) (hd : d ≠ 14) :
    odd j 3 (nb i d) = 0 := by
  apply PulsePhase.axialZero j _ 2
  rw [stepDepth]
  have := (Dynamic.bounds d).2.2 hd
  norm_num [tip]; omega

theorem reduce (j : CubicSite) (f : CubicSite → ℂ)
    (q : Flyby.Bond) (eq : ∀ i, depth j+5 ≤ depth i → ∀ d,
      q i d = c19Weight d * dotR (f i) (odd j 3 (nb i d))) :
    PulseWake.moment j 3 q =
      layer j (depth j+5) (fun i => dotR (f i) (odd j 3 (back i))) := by
  unfold PulseWake.moment Flyby.plane layer
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (14:C19Neighbor)]
  · rw [atBack]
    have r : depth (nb i 14) = depth i-2 := retreat i
    by_cases e : depth i = depth j+5
    · rw [ite_eq_left e,ite_eq_left (by omega),eq i e.ge,show c19Weight 14 = 1 by norm_num [c19Weight],one_mul]
      rfl
    · rw [ite_eq_right e]
      split
      · next u =>
        have z : odd j 3 (nb i 14) = 0 :=
          PulsePhase.axialZero j _ 2 (by norm_num [tip]; omega)
        rw [eq i u.1,z]
        simp [dotR]
      · rfl
  · intro d _ hd
    split
    · next c => rw [eq i c.1,noSide j i c.1 d hd]; simp [dotR]
    · rfl
  · simp

theorem interior (j : CubicSite) :
    inside j = layer j (depth j+5)
      (fun i => dotR (launchField j 0 4 i) (odd j 3 (back i))) :=
  reduce j _ _ (fun i h d =>
    PulseWake.relay j (by decide : 2 < 3) i (by norm_num [tip]; omega) d)

theorem springLayer (j : CubicSite) :
    springs j = layer j (depth j+5)
      (fun i => dotR (PulseRecord.spring j i 2 0) (odd j 3 (back i))) := by
  apply reduce
  intro i h d
  rw [PulseRecord.matchSpring j i h]; rfl


theorem oldLayer (j : CubicSite) :
    old j = layer j (depth j+5)
      (fun i => dotR (launchField j 0 3 (back i)) (odd j 3 (back i))) := by
  apply reduce
  intro i h d
  have e : PulseFront.gap j 2 (nb i d) =
      4 * dotR (launchField j 0 3 (nb i d)) (odd j 3 (nb i d)) := rfl
  rw [PulseRecord.previous,e]
  by_cases a : d = 14
  · subst d; rw [mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)]; rfl
  · simp [noSide j i h d a,dotR]

def feed (j i : CubicSite) := Dynamic.gain * odd j 3 (back i)

theorem dotGain (z v : ℂ) : dotR z (Dynamic.gain*v) = (2/361) * dotR z v := by
  have e (a b : ℂ) : dotR a b = dotR b a := by simp [dotR,Complex.mul_re]; ring
  rw [e,Receiver.gainTurn,e v]

theorem feedZero (j i : CubicSite) (h : depth j+6 ≤ depth i) : feed j i = 0 := by
  have z : odd j 3 (back i) = 0 :=
    PulsePhase.axialZero j _ 2 (by rw [retreat]; norm_num [tip]; omega)
  rw [feed,z,mul_zero]

theorem halfArm (j i : CubicSite) (hi : depth i = depth j+5)
    (d : C19Neighbor) (hd : d ≠ 14) (live : launchField j 0 3 (nb i d) ≠ 0) :
    Flyby.offset (lateral j) i d = arm (lateral j) i / 2 := by
  have r : |lateral (nb i d) - lateral j| + depth (nb i d) ≤ tip j 2 :=
    le_of_not_gt (fun a => live ((PulseFront.outside j _ 2 0 a 2 le_rfl).2))
  have v := (Dynamic.bounds d).2.2 hd
  rw [stepDepth] at r
  norm_num [tip] at r
  have e : lateral (nb i d) = lateral j := sub_eq_zero.mp (abs_nonpos_iff.mp (by omega))
  simp [Flyby.offset,arm,e]

theorem mixedRow (j i : CubicSite) (hi : depth i = depth j+5) :
    2 * (∑ d, if depth j+5 ≤ depth i ∧ depth (nb i d) < depth j+5 then
        Flyby.offset (lateral j) i d * mixBond j (feed j) i d else 0) =
      arm (lateral j) i * dotR (PulseRecord.spring j i 2 0) (odd j 3 (back i)) +
      (2/361) * (arm (lateral j) i * dotR (launchField j 0 3 (back i)) (odd j 3 (back i))) := by
  let z := odd j 3 (back i)
  have a := PulseRecord.incoming j i 2 0 (depth j+5) (by norm_num [tip]) z
  rw [PulseRecord.entering,Finset.sum_filter] at a
  have q : dotR (PulseRecord.spring j i 2 0) z =
      (2/361) * ∑ d, if depth (nb i d) < depth j+5 then
        c19Weight d * dotR (launchField j 0 3 (nb i d)) z else 0 := by
    rw [a]; ring
  have k : (∑ d : C19Neighbor, if d = 14 then
      (2/361) * (arm (lateral j) i * dotR (launchField j 0 3 (back i)) z) else 0) =
      (2/361) * (arm (lateral j) i * dotR (launchField j 0 3 (back i)) z) := by simp
  unfold z at q k
  rw [q,← k,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  simp only [hi.ge,true_and,mixBond,feed,dotGain]
  by_cases hd : d = 14
  · subst d
    have b : depth (nb i 14) < depth j+5 := by change depth (back i) < _; rw [retreat]; omega
    simp only [b,ite_true,atBack,show c19Weight 14 = 1 by norm_num [c19Weight]]
    unfold back
    ring
  · rw [ite_eq_right hd]
    by_cases live : launchField j 0 3 (nb i d) = 0
    · simp [live,dotR]
    · rw [halfArm j i hi d hd live]
      split <;> ring

theorem mixed (j : CubicSite) :
    2 * mix j (feed j) = springs j + (2/361) * old j := by
  rw [springLayer,oldLayer]
  unfold mix PulseWake.moment Flyby.plane layer
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : depth i = depth j+5
  · rw [ite_eq_left hi,ite_eq_left hi]
    exact mixedRow j i hi
  · rcases lt_or_gt_of_ne hi with l|g
    · simp [hi,not_le.mpr l]
    · simp [hi,mixBond,feedZero j i (by omega),dotR]

theorem deeper (j : CubicSite) :
    layer j (depth j+5) (fun i => dotR (launchField j 0 4 i) (feed j i)) =
      (2/361) * inside j := by
  rw [interior]
  unfold layer
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [feed,dotGain]
  split <;> ring

/-- The area term in the χ equation, evaluated on the coupled history at layer 3. -/
def area (j i : CubicSite) (s : ℝ) :=
  let x := lit (setup j) s 3
  Dynamic.gain * ∑ e : C19Neighbor,
    (c19Weight e:ℂ) * (adj (x.psi i) (W x (nb i e)) 0 / 361)

def skewPart (j : CubicSite) (f : CubicSite → ℝ → ℂ) (i : CubicSite) (s : ℝ) :=
  (f i s - f (mirror (lateral j) i) s)/2

def variation (j : CubicSite) (n : ℕ) := skewPart j (fun i s => launchField j s n i)

def areaRate (j i : CubicSite) := deriv (skewPart j (area j) i) 0

theorem response (j i : CubicSite) (n : ℕ) : HasDerivAt (variation j n i) (odd j n i) 0 := by
  rw [PulseWake.odd,PulseTail.oddResponse]
  exact ((OpticalReflection.response (setup j) n i).sub
    (OpticalReflection.response (setup j) n (mirror (lateral j) i))).div_const 2

theorem launch (j i : CubicSite) (h : depth j+5 ≤ depth i) {s : ℝ}
    (hb : Bath (Stage2.history s)) :
    launchField j s 4 i = PulseRecord.spring j i 2 s - area j i s := by
  have a : Dynamic.axial (lit (setup j) s 3) i :=
    packetCone exampleLaunch (Real.pi/3) (tandem j) (depth j) hb 2 i (by omega)
  have b : Dynamic.axial (lit (setup j) s 2) i :=
    packetCone exampleLaunch (Real.pi/3) (tandem j) (depth j) hb 1 i (by omega)
  have f : Stage1.FreelyEvolves Wave.tick (lit (setup j) s) := launched _ _ _ _ _
  have e := (forceAtRest f 2 i b a).1
  simp only [dc,b.1,sub_zero,pullC,mul_sub,Finset.sum_sub_distrib] at e
  exact e

theorem springRate (j i : CubicSite) (h : depth j+5 ≤ depth i) :
    HasDerivAt (skewPart j (fun l s => PulseRecord.spring j l 2 s) i) (feed j i) 0 := by
  have eq : skewPart j (fun l s => PulseRecord.spring j l 2 s) i =
      fun s => Dynamic.gain * ∑ d, (c19Weight d:ℂ) * variation j 3 (nb i d) s := by
    funext s
    let g (d : C19Neighbor) := (c19Weight d:ℂ) *
      launchField j s 3 (nb (mirror (lateral j) i) d)
    have r : ∑ d, g d = ∑ d, g (flipDir d) :=
      (Fintype.sum_equiv flipDir _ _ (fun _ => rfl)).symm
    unfold g at r
    simp only [skewPart,PulseRecord.spring]
    rw [r,← mul_sub,← Finset.sum_sub_distrib,mul_div_assoc,Finset.sum_div]
    apply congrArg (Dynamic.gain * ·)
    apply Finset.sum_congr rfl
    intro d _
    rw [keepWeight,← mirroredNeighbor,variation,skewPart]
    ring
  have k : feed j i = Dynamic.gain * ∑ d, (c19Weight d:ℂ) * odd j 3 (nb i d) := by
    rw [Finset.sum_eq_single (14:C19Neighbor)]
    · rw [show c19Weight 14 = 1 by norm_num [c19Weight],Complex.ofReal_one,one_mul]; rfl
    · intro d _ hd; rw [noSide j i h d hd,mul_zero]
    · simp
  rw [eq,k]
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro d _
  exact (response j _ _).const_mul _

theorem rateLaw (j i : CubicSite) (h : depth j+5 ≤ depth i) :
    odd j 4 i = feed j i - areaRate j i := by
  have a := (springRate j i h).sub (response j i 4)
  have p : HasDerivAt (skewPart j (area j) i) (feed j i - odd j 4 i) 0 := by
    apply a.congr_of_eventuallyEq
    filter_upwards [environment] with s hs
    simp only [Pi.sub_apply,variation,skewPart,launch j i h hs.1,
      launch j (mirror (lateral j) i) (by rwa [sameDepth]) hs.1]
    ring
  rw [areaRate,p.deriv,sub_sub_cancel]

/-- At depth two, only the long backward diagonal can hit the launch site. -/
theorem ray (j i : CubicSite) (h : depth j+2 ≤ depth i) :
    rayWeight j i = if back i = j then 1 else 0 := by
  rw [rayWeight,Finset.sum_eq_single (14:C19Neighbor)]
  · rw [show c19Weight 14 = 1 by norm_num [c19Weight]]
    rfl
  · intro d _ hd
    have ne : nb i d ≠ j := by
      intro e
      have r := congrArg depth e
      rw [stepDepth] at r
      have := (Dynamic.bounds d).2.2 hd
      omega
    exact ite_eq_right ne
  · simp

def factor : ℝ := 1 + Stage2.bath/361

theorem path (j i : CubicSite) (h : depth j+3 ≤ depth i) (d : C19Neighbor) :
    pathBase j i d = c19Weight d * rayWeight j (nb i d) * factor := by
  have z : depth j < depth (nb i d) := by rw [stepDepth]; have := (Dynamic.bounds d).1; omega
  rw [pathBase,pathMass,ite_eq_left z]; rfl

theorem longOnly (j i : CubicSite) (h : depth j+4 ≤ depth i) :
    PulseWake.shape j i = rayWeight j (back i) * factor := by
  rw [PulseWake.shape,Finset.sum_eq_single (14:C19Neighbor)]
  · rw [path j i (by omega),show c19Weight 14 = 1 by norm_num [c19Weight],one_mul]
    rfl
  · intro d _ hd
    have e : depth j + 3 ≤ depth (nb i d) := by
      rw [stepDepth]; have := (Dynamic.bounds d).2.2 hd; omega
    have b : back (nb i d) ≠ j := by
      intro u
      have r := congrArg depth u
      rw [retreat] at r; omega
    rw [path j i (by omega),ray j _ (by omega),ite_eq_right b,mul_zero,zero_mul]
  · simp

/-- The two orders of the long diagonal and a short step have equal control weight. -/
theorem orders (j i : CubicSite) (h : depth i = depth j+3) :
    PulseWake.shape j i = 2 * (rayWeight j (back i) * factor) := by
  have lo : depth (back i) = depth j+1 := by rw [retreat,h]; omega
  have off : nb (back i) 14 ≠ j := by
    change back (back i) ≠ j
    intro e
    have r := congrArg depth e
    rw [retreat] at r; omega
  have a : (∑ d : C19Neighbor, (if nb (back i) d = j then c19Weight d else 0) * factor) =
      rayWeight j (back i) * factor := by rw [rayWeight,Finset.sum_mul]
  have b : (∑ d : C19Neighbor, if d = 14 then rayWeight j (back i) * factor else 0) =
      rayWeight j (back i) * factor := by simp
  rw [PulseWake.shape,two_mul]
  refine Eq.trans ?_ (congrArg₂ (· + ·) a b)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  rw [path j i h.ge]
  by_cases hd : d = 14
  · subst d
    rw [ite_eq_right off,ite_eq_left rfl,show c19Weight 14 = 1 by norm_num [c19Weight],
      one_mul,zero_mul,zero_add]
    rfl
  · have e : depth j + 2 ≤ depth (nb i d) := by
      rw [stepDepth]; have := (Dynamic.bounds d).2.2 hd; omega
    have k : back (nb i d) = nb (back i) d := commuteStep i d 14
    rw [ray j _ e,k,ite_eq_right hd]
    split <;> ring

theorem ratio (j i : CubicSite) (h : depth i = depth j+5) :
    PulseWake.totalShape j i = (3/2) * PulseWake.shape j (back i) := by
  have lo : depth (back i) = depth j+3 := by rw [retreat,h]; omega
  have a : (∑ d : C19Neighbor, if d = 14 then rayWeight j (back (back i)) * factor else 0) =
      rayWeight j (back (back i)) * factor := by simp
  have b : PulseWake.totalShape j i =
      PulseWake.shape j (back i) + rayWeight j (back (back i)) * factor := by
    unfold PulseWake.totalShape
    conv_rhs => arg 1; rw [PulseWake.shape]
    rw [← a,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    rw [path j (back i) lo.ge]
    by_cases hd : d = 14
    · subst d
      rw [ite_eq_left rfl,show c19Weight 14 = 1 by norm_num [c19Weight],one_mul,one_mul]
      change PulseWake.shape j (back i) = _
      rw [orders j _ lo,two_mul]; rfl
    · have e : depth j+4 ≤ depth (nb i d) := by
        rw [stepDepth]; have := (Dynamic.bounds d).2.2 hd; omega
      have k : back (nb i d) = nb (back i) d := commuteStep i d 14
      rw [longOnly j _ e,k,ite_eq_right hd,add_zero,mul_assoc]
  rw [b,orders j _ lo]
  ring

theorem springExact (j : CubicSite) : springs j = (3/361) * old j := by
  rw [springLayer,oldLayer]
  unfold layer
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  split
  · next h =>
    have e : depth j+3 ≤ depth (back i) := by rw [retreat,h]; omega
    simp only [PulseRecord.matchSpring j i h.ge,Receiver.gainTurn,PulseWake.scale,
      ratio j i h,PulseWake.aligned e]
    ring
  · ring

def loss (j : CubicSite) :=
  layer j (depth j+5) (fun i => dotR (launchField j 0 4 i) (areaRate j i))

theorem fifth (j : CubicSite) : band j 5 = (2/361) * inside j - loss j := by
  rw [← deeper]
  unfold band loss layer
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split
  · next h =>
    simp only [contrast,rateLaw j i h.ge,dotR,star_sub,mul_sub,Complex.sub_re]
  · simp

theorem blend (j : CubicSite) :
    mix j (odd j 4) = (5/722) * old j - mix j (areaRate j) := by
  have b : mix j (feed j) = (5/722) * old j := by
    linarith only [mixed j,springExact j]
  rw [← b]
  unfold mix PulseWake.moment Flyby.plane
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  split
  · next h =>
    simp only [mixBond,rateLaw j i h.1,dotR,star_sub,mul_sub,Complex.sub_re]
  · simp

theorem outerFeed (j : CubicSite) :
    PulseRecord.upperGap j = (18/361) * inside j + (band j 4 - 9 * loss j) := by
  rw [upper,fifth]; ring

theorem innerFeed (j : CubicSite) :
    PulseRecord.known j + PulseWake.moment j 3 (PulseRecord.current j 2) =
      (727/722) * old j + (343/361) * inside j +
      (band j 3 + 9 * band j 4 - mix j (areaRate j) + 9 * loss j) := by
  have a : PulseRecord.known j = inside j + old j := rfl
  rw [lower,fifth,blend,a]; ring

theorem firstNeg (j : CubicSite) (hj : 0 < lateral j) : old j < 0 :=
  (PulseRecord.oldSign j hj).trans_lt (PulseFront.strictPlane j hj)

theorem both (j : CubicSite) (hj : 0 < lateral j) (far : depth j+6 < 0) :
    (727/722) * old j + (343/361) * inside j < 0 ∧ (18/361) * inside j < 0 :=
  have e : inside j < 0 := PulsePhase.inward j hj far (by decide : 2 < 3)
  ⟨add_neg (mul_neg_of_pos_of_neg (by norm_num) (firstNeg j hj))
      (mul_neg_of_pos_of_neg (by norm_num) e),mul_neg_of_pos_of_neg (by norm_num) e⟩

theorem floorBound (j : CubicSite) (hj : 0 < lateral j) (far : depth j + 6 < 0) :
    (633/361) * springs j ≤ inside j := by
  unfold inside springs
  rw [PulseWake.coupled j (by decide : 2 < 3)]
  unfold PulseWake.moment Flyby.plane
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d _
  split
  · next h => linarith only [(abs_le.mp (PulsePhase.crossing j i hj far d h)).2]
  · simp

theorem rangeBound (j : CubicSite) (hj : 0 < lateral j) (far : depth j+6 < 0) :
    267/130321 ≤ inside j / old j ∧ inside j / old j ≤ 1899/130321 := by
  have n := firstNeg j hj
  have m : inside j ≤ (89/361) * springs j := PulsePhase.margin j hj far (by decide : 2 < 3)
  rw [le_div_iff_of_neg n,div_le_iff_of_neg n]
  constructor <;> linarith only [m,springExact j,floorBound j hj far]

def prior (j i : CubicSite) := dotR (launchField j 0 3 i) (odd j 3 i)

theorem centerPrior (j : CubicSite) :
    layer j (depth j+4) (prior j) = 0 := by
  unfold layer
  apply Finset.sum_eq_zero
  intro i _
  split
  · next h =>
    have e := PulsePhase.axialZero j i 2 (by norm_num [tip]; omega)
    simp [prior,e,dotR]
  · rfl

theorem priorLayer (j : CubicSite) :
    layer j (depth j+3) (prior j) = old j := by
  have off (i : CubicSite) (h : i ∉ reach (tandem j) 3) : prior j i = 0 := by
    have z : launchField j 0 3 i = 0 := (Carrier.silent (setup j) 0 (N:=3) h 3 le_rfl).1
    simp [prior,z,dotR]
  have b : PulseRecord.previous j 2 = upstream (prior j) := by
    funext i d
    have e : PulseFront.gap j 2 (nb i d) = 4 * prior j (nb i d) := rfl
    rw [PulseRecord.previous,e,upstream]; ring
  unfold old
  rw [b]
  change _ = cut j (depth j+5) _
  rw [sumBelow _ _ _ off,show depth j+5-2 = depth j+3 by omega,
    show depth j+5-1 = depth j+4 by omega,centerPrior,mul_zero,add_zero]

def kick (j i : CubicSite) := OpticalReflection.drive (setup j) 0 2 i
def change (j i : CubicSite) := PulseTail.force (tandemShot j 0) 2 i

theorem carry (j i : CubicSite) (h : depth j+3 ≤ depth i) :
    launchField j 0 4 i = 2 * launchField j 0 3 i + kick j i ∧
    odd j 4 i = 2 * odd j 3 i + change j i := by
  have a : tip j 1 < depth i := by norm_num [tip]; omega
  have b : launchField j 0 2 i = 0 :=
    (PulseFront.outside j i 1 0 (by have := abs_nonneg (lateral i-lateral j); omega) 1 le_rfl).2
  have z : odd j 2 i = 0 := PulseWake.dark j i 1 1 le_rfl a
  constructor
  · have eq : launchField j 0 4 i = 2 * launchField j 0 3 i - launchField j 0 2 i + kick j i :=
      OpticalReflection.evolveStep (setup j) 0 i 2
    rw [eq,b,sub_zero]
  · have eq : odd j 4 i + odd j 2 i = 2 * odd j 3 i + change j i := by
      let F := Accumulated.trace (PulseTail.force (tandemShot j 0)) i
      change Accumulated.travel F 4 + Accumulated.travel F 2 =
        2 * Accumulated.travel F 3 + F 2
      rw [Accumulated.travelStep F 3,Accumulated.travelStep F 2,Accumulated.impulseStep F 2]
      ring
    rwa [z,add_zero] at eq

def correction (j i : CubicSite) :=
  2 * dotR (kick j i) (odd j 3 i) + dotR (launchField j 0 4 i) (change j i)

theorem localBalance (j i : CubicSite) (h : depth j+3 ≤ depth i) :
    contrast j i = 4 * prior j i + correction j i := by
  obtain ⟨a,b⟩ := carry j i h
  rw [contrast,prior,correction,a,b]
  simp only [two_mul,star_add,dotR,mul_add,add_mul,Complex.add_re]
  ring

theorem history (j : CubicSite) :
    band j 3 = 4 * old j + layer j (depth j+3) (correction j) := by
  rw [← priorLayer]
  unfold band layer
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split
  · next h => rw [localBalance j i h.ge]; ring
  · ring

theorem middle (j : CubicSite) :
    band j 4 = layer j (depth j+4) (fun i => dotR (launchField j 0 4 i) (change j i)) := by
  unfold band layer
  apply Finset.sum_congr rfl
  intro i _
  split
  · next h =>
    have e := PulsePhase.axialZero j i 2 (by norm_num [tip]; omega)
    simp only [contrast,(carry j i (by omega)).2,e,mul_zero,zero_add]
  · rfl

def forwardRatio (j : CubicSite) :=
  reading j 3 0 (depth j+5) mass / reading j 3 0 (depth j+6) mass

/-- Components already fixed before differentiating the next force. -/
def retained (j : CubicSite) :=
  (3615/722) * old j + ((343 - 18 * forwardRatio j) / 361) * inside j

def work (j : CubicSite) :=
  layer j (depth j+3) (correction j) +
    (9-forwardRatio j) * layer j (depth j+4) (fun i => dotR (launchField j 0 4 i) (change j i)) -
    mix j (areaRate j) + 9*(1+forwardRatio j)*loss j

theorem signed (j : CubicSite) :
    PulseRecord.known j + PulseRecord.lastChange j = retained j + work j := by
  rw [PulseRecord.lastChange,← add_sub_assoc,innerFeed,outerFeed,history,middle]
  unfold retained work forwardRatio
  ring

/-- Exact direction test using only force variations through the third update.
The two control normalizations remain distinct. -/
theorem direction (j : CubicSite) (ω : ℝ) :
    Joint.slopeAt (tandemShot j 3) ω (PulseRecord.span j) < 0 ↔
      -retained j < work j := by
  rw [PulseRecord.turnTest]
  constructor <;> intro h <;> linarith only [h,signed j]

theorem denominators (j : CubicSite) : 0 < forwardRatio j :=
  div_pos (PulseRecord.span j).enter (PulseRecord.span j).leave

/-- The exact crossover in the part passed down from earlier responses.
It is a ratio of two positive control readings, not a free parameter. -/
def threshold (j : CubicSite) :=
  (343 + (3615/2) * (old j / inside j)) / 18

theorem scaled (j : CubicSite) (hj : 0 < lateral j) (far : depth j + 6 < 0) :
    retained j = (18/361) * (-inside j) * (forwardRatio j - threshold j) := by
  have e : inside j < 0 := PulsePhase.inward j hj far (by decide : 2 < 3)
  unfold retained threshold
  field_simp [e.ne]
  ring

theorem limits (j : CubicSite) (hj : 0 < lateral j) (far : depth j+6 < 0) :
    (343 + (3615/2)*(130321/1899))/18 ≤ threshold j ∧
      threshold j ≤ (343 + (3615/2)*(130321/267))/18 := by
  have n : inside j < 0 := PulsePhase.inward j hj far (by decide : 2 < 3)
  have m := firstNeg j hj
  obtain ⟨a,b⟩ := rangeBound j hj far
  rw [le_div_iff_of_neg m] at a
  rw [div_le_iff_of_neg m] at b
  have r : 130321/1899 ≤ old j / inside j := by
    rw [le_div_iff_of_neg n]
    linarith only [b]
  have s : old j / inside j ≤ 130321/267 := by
    rw [div_le_iff_of_neg n]
    linarith only [a]
  unfold threshold
  constructor <;> linarith only [r,s]

theorem turning (j : CubicSite) (hj : 0 < lateral j) (far : depth j+6 < 0) (ω : ℝ) :
    Joint.slopeAt (tandemShot j 3) ω (PulseRecord.span j) < 0 ↔
      (18/361) * (-inside j) * (threshold j - forwardRatio j) < work j := by
  rw [direction,scaled j hj far]
  rw [← neg_sub (forwardRatio j) (threshold j),mul_neg _ (forwardRatio j - threshold j)]

theorem needForce (j : CubicSite) (hj : 0 < lateral j) (far : depth j+6 < 0)
    (ω : ℝ) (turn : Joint.slopeAt (tandemShot j 3) ω (PulseRecord.span j) < 0) :
    6910 < forwardRatio j ∨ 0 < work j := by
  by_cases h : 6910 < forwardRatio j
  · exact Or.inl h
  have gap : 0 < threshold j - forwardRatio j := by linarith only [(limits j hj far).1,h]
  have n : inside j < 0 := PulsePhase.inward j hj far (by decide : 2 < 3)
  exact Or.inr ((mul_pos (mul_pos (by norm_num) (neg_pos.mpr n)) gap).trans
    ((turning j hj far ω).mp turn))

/- The same stencil cancellation at any recording time. -/
def endPower (x : Shot) (i : CubicSite) :=
  dotR (PulseTail.control x x.N i) (PulseTail.delta x x.N i) +
  dotR (PulseTail.control x (x.N+1) i) (PulseTail.delta x (x.N+1) i)

def crossTime (x : Shot) (i l : CubicSite) :=
  dotR (PulseTail.control x (x.N+1) l) (PulseTail.delta x x.N i) +
  dotR (PulseTail.control x x.N l) (PulseTail.delta x (x.N+1) i)

def mixedEnd (x : Shot) : Flyby.Bond := fun i d =>
  c19Weight d * (crossTime x i (nb i d) - crossTime x (nb i d) i)

def fullBond (x : Shot) :=
  Accumulated.accumulated (PulseTail.control x) (PulseTail.force x) x.N

theorem boundary (x : Shot) (i : CubicSite) (d : C19Neighbor) :
    2 * (fullBond x i d - PulseTail.partialBond x x.N i d) - mixedEnd x i d =
      upstream (endPower x) i d - downstreamSite (endPower x) i d := by
  rw [fullBond,Accumulated.accumulated,PulseRecord.finish,PulseRecord.finish]
  simp only [PulseTail.partialBond,mixedEnd,crossTime,upstream,downstreamSite,endPower,
    dotR,sub_mul,Complex.sub_re]
  ring

theorem endOff (j : CubicSite) (N : ℕ) (i : CubicSite) (off : i ∉ reach (tandem j) N) :
    endPower (tandemShot j N) i = 0 := by
  have z := Carrier.silent (setup j) 0 (N:=N) off N le_rfl
  have p : PulseTail.control (tandemShot j N) N i = 0 := z.1
  have q : PulseTail.control (tandemShot j N) (N+1) i = 0 := z.2
  change dotR (PulseTail.control (tandemShot j N) N i) _ +
    dotR (PulseTail.control (tandemShot j N) (N+1) i) _ = 0
  simp [p,q,dotR]

def storage (j : CubicSite) (N : ℕ) (t : ℤ) :=
  let v := fun k => planeSum j N k (endPower (tandemShot j N))
  v (t-2) + 10*v (t-1) + v t

def residual (j : CubicSite) (N : ℕ) (t : ℤ) :=
  let x := tandemShot j N
  2 * (rowSum j N t (fullBond x) - rowSum j N t (PulseTail.partialBond x N)) -
    rowSum j N t (mixedEnd x)

theorem difference (j : CubicSite) (N : ℕ) (t : ℤ) :
    residual j N t = storage j N t - storage j N (t+1) := by
  let x := tandemShot j N
  have e : residual j N t =
      rowSum j N t (upstream (endPower x)) - rowSum j N t (downstreamSite (endPower x)) := by
    change 2 * (rowSum j N t (fullBond x) - rowSum j N t (PulseTail.partialBond x x.N)) -
      rowSum j N t (mixedEnd x) = _
    unfold rowSum Flyby.plane
    rw [← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    split
    · rw [← mul_sub,mul_left_comm,← mul_sub,← mul_sub,boundary]
    · ring
  rw [e,below j N t _ (endOff j N),above]
  dsimp only [storage,x]
  rw [show t+1-2=t-1 by omega,show t+1-1=t by omega]
  ring

/-- The signed storage part across an entire stack of planes is fixed by its ends. -/
theorem stack (j : CubicSite) (N : ℕ) (t : ℤ) (k : ℕ) :
    ∑ a ∈ Finset.range k, residual j N (t+a) =
      storage j N t - storage j N (t+k) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,difference,Nat.cast_succ,← add_assoc]
    ring

theorem observed (j : CubicSite) (N : ℕ) (t : ℤ) (ω : ℝ) :
    let x := tandemShot j N
    Joint.planeRate x ω t =
      PulseTail.plane x N t + (rowSum j N t (mixedEnd x) +
        (storage j N t - storage j N (t+1))) / 2 / reading j N 0 t mass := by
  intro x
  have a : Joint.planeRate x ω t = rowSum j N t (fullBond x) / reading j N 0 t mass := by
    rw [Accumulated.measure,Accumulated.atPlane,PulseTail.shared]
    rfl
  rw [a,← difference]
  change _ = rowSum j N t (PulseTail.partialBond x N) / reading j N 0 t mass +
    (rowSum j N t (mixedEnd x) + (2 * (rowSum j N t (fullBond x) -
      rowSum j N t (PulseTail.partialBond x N)) - rowSum j N t (mixedEnd x))) / 2 /
      reading j N 0 t mass
  ring

end LightDeflection.PulseSlice
