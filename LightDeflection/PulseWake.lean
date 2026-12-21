import LightDeflection.PulseFront
import LightDeflection.PairRim
import LightDeflection.Stability
noncomputable section
namespace LightDeflection.PulseWake
open LeanMetric Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.Joint
open LightDeflection.PulseTail (tandemShot)
set_option maxHeartbeats 1000000


def odd (j : CubicSite) (k : ℕ) (i : CubicSite) :=
  PulseTail.delta (tandemShot j 0) k i

theorem independent (j : CubicSite) (N k : ℕ) (i : CubicSite) :
    PulseTail.delta (tandemShot j N) k i = odd j k i := rfl

theorem dark (j i : CubicSite) (m k : ℕ) (hk : k ≤ m) (h : PulseFront.tip j m < depth i) :
    odd j (k+1) i = 0 := by
  have zero (l : CubicSite) (hl : PulseFront.tip j m < depth l) :
      twiceSummed (OpticalReflection.sensitivity (setup j)) (k+1) l = 0 := by
    have d := OpticalReflection.response (setup j) (k+1) l
    have q : (fun s => OpticalReflection.wave (setup j) s (k+1) l) = fun _ : ℝ => (0:ℂ) := by
      funext s
      exact (PulseFront.outside j l m s (by have := abs_nonneg (lateral l - lateral j); omega) k hk).2
    rw [q] at d
    exact d.unique (hasDerivAt_const _ _)
  rw [odd,PulseTail.oddResponse]
  simp only [tandemShot,oddPart,zero i h,zero (mirror (lateral j) i) (by rwa [sameDepth]),
    sub_self,zero_div]

theorem firstSum (j : CubicSite) {N m : ℕ} (hn : m < N) (i l : CubicSite) :
    PulseTail.kept (tandemShot j N) (m+1) i l =
      ∑ k ∈ Finset.range (m+1),
        dotR (2 * (launchField j 0 k l - launchField j 0 (k+2) l)) (odd j (k+1) i) := by
  unfold PulseTail.kept PulseTail.early
  rw [← Finset.sum_filter]
  have e : (Finset.range (tandemShot j N).N).filter (fun k => k < m+1) = Finset.range (m+1) := by
    ext k
    simp only [tandemShot,Finset.mem_filter,Finset.mem_range]; omega
  rw [e]; rfl

/-- First interior contribution at a crossed site, after removing both final terms.
N is the actual recording duration and may be arbitrarily long. -/
theorem relay (j : CubicSite) {N m : ℕ} (hn : m < N) (i : CubicSite)
    (h : PulseFront.tip j m < depth i) (d : C19Neighbor) :
    PulseTail.partialBond (tandemShot j N) (m+1) i d =
      c19Weight d * dotR (launchField j 0 (m+2) i) (odd j (m+1) (nb i d)) := by
  have a := PulseFront.outside j i m 0 (by have := abs_nonneg (lateral i - lateral j); omega)
  have u : PulseTail.kept (tandemShot j N) (m+1) i (nb i d) = 0 := by
    rw [firstSum j hn]
    apply Finset.sum_eq_zero
    intro k hk
    simp [dark j i m k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) h,dotR]
  have v : PulseTail.kept (tandemShot j N) (m+1) (nb i d) i =
      -2 * dotR (launchField j 0 (m+2) i) (odd j (m+1) (nb i d)) := by
    rw [firstSum j hn,Finset.sum_range_succ]
    have z (k : ℕ) (hk : k ∈ Finset.range m) :
        dotR (2 * (launchField j 0 k i - launchField j 0 (k+2) i)) (odd j (k+1) (nb i d)) = 0 := by
      have t := Finset.mem_range.mp hk
      simp [(a k t.le).1,(a (k+1) t).2,dotR]
    rw [Finset.sum_eq_zero z,zero_add,(a m le_rfl).1]
    simp only [dotR,two_mul,add_mul,neg_mul,zero_sub,Complex.add_re,Complex.neg_re]
    ring
  rw [PulseTail.partialBond,u,v]; ring

def direct (j : CubicSite) (m : ℕ) (i : CubicSite) (d : C19Neighbor) :=
  dotR (Dynamic.gain * ((c19Weight d:ℂ) * launchField j 0 (m+1) (nb i d)))
    (odd j (m+1) (nb i d))

theorem spring (j : CubicSite) (m : ℕ) (i : CubicSite) (d : C19Neighbor) :
    direct j m i d = (2/361) * c19Weight d * (PulseFront.gap j m (nb i d) / 4) := by
  have u (w : ℝ) (a b : ℂ) : dotR ((w:ℂ)*a) b = w * dotR a b := by
    simp [dotR,Complex.mul_re,Complex.mul_im]; ring
  rw [direct,Receiver.gainTurn,u]
  have e : PulseFront.gap j m (nb i d) =
      4 * dotR (launchField j 0 (m+1) (nb i d)) (odd j (m+1) (nb i d)) := rfl
  rw [e]; ring

theorem advanceLaw (j : CubicSite) (m : ℕ) (hm : 0 < m) (i : CubicSite)
    (hi : PulseFront.tip j m < depth i) :
    let x := lit (setup j) 0 (m+1)
    launchField j 0 (m+2) i = Dynamic.gain * ∑ d : C19Neighbor,
      (c19Weight d:ℂ) * pullC x i (nb i d) 0 := by
  have hb := environment.self_of_nhds.1
  have a : Dynamic.axial (lit (setup j) 0 (m+1)) i :=
    packetCone exampleLaunch (Real.pi/3) (tandem j) (depth j) hb m i hi
  have b : Dynamic.axial (lit (setup j) 0 m) i := by
    cases m with
    | zero => omega
    | succ k =>
      exact packetCone exampleLaunch (Real.pi/3) (tandem j) (depth j) hb k i
        (by unfold PulseFront.tip at hi; omega)
  have f : Stage1.FreelyEvolves Wave.tick (lit (setup j) 0) := launched _ _ _ _ _
  have eq := (forceAtRest f m i b a).1
  simpa only [dc,b.1,sub_zero,launchField,Carrier.amp] using eq

def moment (j : CubicSite) (N : ℕ) (f : Flyby.Bond) :=
  Flyby.plane (PulseFront.screen j N) (depth j+5) (Flyby.offset (lateral j)) f

def directBond (j : CubicSite) : Flyby.Bond := fun i d => c19Weight d * direct j 2 i d

theorem initialMargin (j : CubicSite) (hj : 0 < lateral j) {N : ℕ} (hn : 2 ≤ N) :
    moment j N (directBond j) ≤
      (2/361) * PulseFront.lastPlane j 2 (depth j + 5) (Flyby.offset (lateral j)) (PulseFront.gap j 2) := by
  have more : PulseFront.screen j 2 ⊆ PulseFront.screen j N :=
    reachMono _ (Nat.succ_le_succ hn)
  unfold moment PulseFront.lastPlane Flyby.plane
  rw [Finset.mul_sum]
  let f (i : CubicSite) (d : C19Neighbor) :=
    if depth j+5 ≤ depth i ∧ depth (nb i d) < depth j+5 then
      Flyby.offset (lateral j) i d * directBond j i d else 0
  have h (i : CubicSite) (d : C19Neighbor) :
      f i d ≤ (2/361) * (if depth j+5 ≤ depth i ∧ depth (nb i d) < depth j+5 then
        Flyby.offset (lateral j) i d * (c19Weight d * (PulseFront.gap j 2 (nb i d) / 4)) else 0) ∧
      f i d ≤ 0 := by
    unfold f
    split
    · next c =>
      have k := mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℝ) ≤ 2/361)
        (PulseFront.eachCrossing j i hj d c)
      have t : 1 ≤ c19Weight d := by unfold c19Weight; split <;> norm_num
      rw [directBond,spring]
      have e := mul_le_mul_of_nonpos_right t k
      rw [one_mul] at e
      constructor <;> linarith only [k,e]
    · simp
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonpos
    (f:=fun i => ∑ d, f i d) more (fun i _ _ => Finset.sum_nonpos fun d _ => (h i d).2))
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun d _ => (h i d).1

theorem directInward (j : CubicSite) (hj : 0 < lateral j) {N : ℕ} (hn : 2 ≤ N) :
    moment j N (directBond j) < 0 :=
  (initialMargin j hj hn).trans_lt
    (mul_neg_of_pos_of_neg (by norm_num) (PulseFront.strictPlane j hj))

def shape (j l : CubicSite) := ∑ e, pathBase j l e

theorem positiveShape (j l : CubicSite) : 0 ≤ shape j l :=
  Finset.sum_nonneg fun e _ => baseNonneg _ _ e

/-- The forward-depth condition also covers the central axis, where
the off-axis hypothesis of thirdLayer is unavailable. -/
theorem forwardPaths {j i : CubicSite} {s : ℝ} (hb : Bath (Stage2.history s))
    (h : depth j + 3 ≤ depth i) :
    launchField j s 3 i = launchGain j * pathsTo j i s := by
  have t := initial exampleLaunch (Real.pi/3) (tandemTip j) s
  have old := (toAxial (t.now i (by omega)) (hb.axis 1 i)).1
  have now : launchField j s 2 i = 0 :=
    (PulseFront.outside j i 1 s (by
      have := abs_nonneg (lateral i - lateral j); norm_num [PulseFront.tip]; omega) 1 le_rfl).2
  obtain ⟨u,v,w⟩ := layerMatter (j:=j) hb i (by omega)
  have g := emission (q:=lit (setup j) s) t.free i old now v u
  change (lit (setup j) s 3).chi i 0 = _
  rw [g,pathsTo,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  have lo : depth j < depth (nb i d) := by
    rw [stepDepth]; have := (LightDeflection.Dynamic.bounds d).1; omega
  have n : nb i d ≠ j := by intro e; rw [e] at lo; exact lt_irrefl _ lo
  obtain ⟨u',_,w'⟩ := layerMatter (j:=j) hb _ lo.le
  have amp : (lit (setup j) s 2).chi (nb i d) 0 = _ := firstLayer j s _ lo.le n
  rw [alongBond v u',w,w',amp,show bathAt j i s = matter2 i s from ite_eq_left (by omega),pathMass,launchGain]
  push_cast
  ring

theorem aligned {j i : CubicSite} (h : depth j + 3 ≤ depth i) :
    launchField j 0 3 i = (shape j i:ℂ) * launchGain j := by
  have p : pathsTo j i 0 = (shape j i:ℂ) :=
    Complex.ext (startPaths j i).1 (startPaths j i).2
  rw [forwardPaths environment.self_of_nhds.1 h,p,mul_comm]

theorem noPath {j i : CubicSite} (h : depth j + 3 ≤ depth i) (z : shape j i = 0) :
    twiceSummed (OpticalReflection.sensitivity (setup j)) 3 i = 0 := by
  have paths (s : ℝ) : pathsTo j i s = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    have a : pathBase j i e = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun d _ => baseNonneg j i d)).mp z e (Finset.mem_univ _)
    have b := (mul_eq_zero.mp a).resolve_right (baseFactor j i e).ne'
    simp only [b,Complex.ofReal_zero,zero_mul]
  apply (OpticalReflection.response (setup j) 3 i).unique
  apply (hasDerivAt_const (0:ℝ) (0:ℂ)).congr_of_eventuallyEq
  filter_upwards [environment] with s hs
  change launchField j s 3 i = 0
  rw [forwardPaths hs.1 h,paths,mul_zero]

theorem noOdd {j i : CubicSite} (h : depth j + 3 ≤ depth i) (z : shape j i = 0) :
    odd j 3 i = 0 := by
  have t : shape j (mirror (lateral j) i) = 0 := (baseFlip j i).trans z
  rw [odd,PulseTail.oddResponse]
  simp only [tandemShot,oddPart,noPath h z,noPath (by rwa [sameDepth]) t,sub_self,zero_div]

theorem scale (w : ℝ) (a b : ℂ) : dotR ((w:ℂ)*a) b = w * dotR a b := by
  simp [dotR,Complex.mul_re,Complex.mul_im]; ring

theorem deepNeighbor {j i : CubicSite} (h : depth j+5 ≤ depth i) (e : C19Neighbor) :
    depth j + 3 ≤ depth (nb i e) := by
  rw [stepDepth]; have := (Dynamic.bounds e).1; omega

theorem projection (j i : CubicSite) (hj : 0 < lateral j) (d : C19Neighbor)
    (h : depth j + 5 ≤ depth i ∧ depth (nb i d) < depth j + 5) :
    Flyby.offset (lateral j) i d * (c19Weight d * dotR (launchGain j) (odd j 3 (nb i d))) ≤ 0 := by
  have l := deepNeighbor h.1 d
  rcases (positiveShape j (nb i d)).eq_or_lt with z|p
  · simp [noOdd l z.symm,dotR]
  have a := PulseFront.eachCrossing j i hj d h
  have eq : PulseFront.gap j 2 (nb i d) =
      4 * dotR (launchField j 0 3 (nb i d)) (odd j 3 (nb i d)) := rfl
  rw [eq,aligned l,scale] at a
  apply nonpos_of_mul_nonpos_right _ p
  linarith only [a]

def totalShape (j i : CubicSite) := ∑ e : C19Neighbor, c19Weight e * shape j (nb i e)

def springBond (j : CubicSite) : Flyby.Bond := fun i d =>
  c19Weight d * dotR (Dynamic.gain * ((totalShape j i:ℂ) * launchGain j)) (odd j 3 (nb i d))

def areaTerm (j i : CubicSite) :=
  let x := lit (setup j) 0 3
  Dynamic.gain * ∑ e : C19Neighbor,
    (c19Weight e:ℂ) * (adj (x.psi i) (W x (nb i e)) 0 / 361)

def areaBond (j : CubicSite) : Flyby.Bond := fun i d =>
  c19Weight d * dotR (areaTerm j i) (odd j 3 (nb i d))

private theorem distribute (x : Q) (i : CubicSite) :
    Dynamic.gain * (∑ d, (c19Weight d:ℂ) * pullC x i (nb i d) 0) =
      Dynamic.gain * (∑ d, (c19Weight d:ℂ) * x.chi (nb i d) 0) -
      Dynamic.gain * ∑ d, (c19Weight d:ℂ) * (adj (x.psi i) (W x (nb i d)) 0 / 361) := by
  simp only [pullC,mul_sub,Finset.sum_sub_distrib]

theorem splitForce (j i : CubicSite) (h : depth j + 5 ≤ depth i) :
    launchField j 0 4 i =
      Dynamic.gain * ((totalShape j i:ℂ) * launchGain j) - areaTerm j i := by
  have deep : PulseFront.tip j 2 < depth i := by norm_num [PulseFront.tip]; omega
  rw [advanceLaw j 2 (by decide) i deep]
  have factor : (∑ d, (c19Weight d:ℂ) * launchField j 0 3 (nb i d)) =
      (totalShape j i:ℂ) * launchGain j := by
    unfold totalShape
    rw [Complex.ofReal_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e _
    rw [aligned (deepNeighbor h e),Complex.ofReal_mul,mul_assoc]
  rw [distribute,← factor]
  rfl

theorem allSprings (j : CubicSite) (hj : 0 < lateral j) (N : ℕ) :
    moment j N (springBond j) ≤ moment j N (directBond j) := by
  unfold moment Flyby.plane
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro d _
  split
  · next h =>
    have le : c19Weight d * shape j (nb i d) ≤ totalShape j i :=
      Finset.single_le_sum (f:=fun e => c19Weight e * shape j (nb i e))
        (fun e _ => mul_nonneg (wPos e).le (positiveShape _ _)) (Finset.mem_univ d)
    have k := mul_le_mul_of_nonpos_right le (projection j i hj d h)
    rw [springBond,directBond,direct,Receiver.gainTurn,Receiver.gainTurn,scale,scale,
      aligned (deepNeighbor h.1 d),scale]
    linarith only [k]
  · exact le_rfl

theorem springInward (j : CubicSite) (hj : 0 < lateral j) {N : ℕ} (hn : 2 ≤ N) :
    moment j N (springBond j) < 0 :=
  (allSprings j hj N).trans_lt (directInward j hj hn)

theorem coupled (j : CubicSite) {N : ℕ} (hn : 2 < N) :
    moment j N (PulseTail.partialBond (tandemShot j N) 3) =
      moment j N (springBond j) - moment j N (areaBond j) := by
  unfold moment Flyby.plane
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  split
  · next h =>
    have deep : PulseFront.tip j 2 < depth i := by norm_num [PulseFront.tip]; omega
    rw [relay j hn i deep d,splitForce j i h.1,springBond,areaBond]
    simp only [dotR,sub_mul,Complex.sub_re]
    ring
  · simp

theorem measured (j : CubicSite) {N : ℕ} (hn : 2 < N) :
    PulseTail.plane (tandemShot j N) 3 (depth j+5) =
      (moment j N (springBond j) - moment j N (areaBond j)) /
        Carrier.net (setup j) 0 N (depth j+5) mass := by
  rw [← coupled j hn]; rfl

abbrev control (j : CubicSite) := lit (setup j) 0

theorem ahead (j i : CubicSite) (k : ℕ) (h : depth j + 2*(k:ℤ) < depth i) :
    same (control j (k+1)) (Stage2.history 0 (k+1)) i :=
  (cone (show Stage1.FreelyEvolves Wave.tick (source exampleLaunch (Real.pi/3) (tandem j))
    from free _ _ _) environment.self_of_nhds.1.free k i).2 h

theorem seedCap (j i : CubicSite) :
    ‖(control j 1).chi i 2 - (Stage2.history 0 1).chi i 2‖ ≤ 35 := by
  by_cases h : depth i ≤ depth j
  · have u : ‖(control j 1).chi i 2‖ ≤ 19 := by
      change ‖(if depth i ≤ depth j then
          (if i ∈ tandem j then (beam exampleLaunch (Real.pi/3) 1).chi i else Dynamic.vacuum.chi i)
          else (Stage2.history 0 1).chi i) 2‖ ≤ 19
      rw [ite_eq_left h]
      by_cases mem : i ∈ tandem j
      · rw [ite_eq_left mem,(launchData _ _ _).2.1,Complex.norm_real,Real.norm_eq_abs]
        change |Real.sqrt 360| ≤ 19
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
      · rw [ite_eq_right mem]; norm_num [Dynamic.vacuum]
    exact (norm_sub_le _ _).trans
      (by linarith only [u,(environment.self_of_nhds.1.radius 1 i).2])
  · rw [(ahead j i 0 (by omega)).2,sub_self,norm_zero]; norm_num

theorem rimCap (j i : CubicSite) (k : ℕ) (h : depth j + 2*(k:ℤ) < depth i) :
    ‖(control j (k+2)).chi i 2‖ ≤ 18 ∧ ‖(control j (k+2)).psi i 2‖ ≤ 8 := by
  have hb := environment.self_of_nhds.1
  have old : same (control j k) (Stage2.history 0 k) i := by
    cases k with
    | zero =>
      have u : ¬depth i ≤ depth j := by omega
      simp [control,lit,setup,Flyby.pair,packet,cross,evolve,Dynamic.join,same,u]
    | succ n => exact ahead j i n (by omega)
  have now := ahead j i k h
  have freeq : Stage1.FreelyEvolves Wave.tick (control j) := launched _ _ _ _ _
  obtain ⟨p,c⟩ := Marker.axialUpdate freeq hb k i old now
  refine ⟨?_,by rw [p]; exact Stability.bathCap _ _⟩
  suffices ∀ d, ‖(control j (k+1)).chi (nb i d) 2 -
      (Stage2.history 0 (k+1)).chi (nb i d) 2‖ ≤ 35 by
    have al (d : C19Neighbor) (hd : 0 ≤ c19Coord 1 d + c19Coord 2 d) :=
      (ahead j (nb i d) k (by rw [stepDepth]; omega)).2
    have g : ‖(control j (k+2)).chi i 2 - (Stage2.history 0 (k+2)).chi i 2‖ ≤ 2 := by
      rw [c,norm_mul,gainNorm]
      exact (mul_le_mul_of_nonneg_left (Marker.lapLimit i now.2 al this)
        (by norm_num : (0:ℝ) ≤ 2/361)).trans (by norm_num)
    linarith only [g,(hb.radius (k+2) i).2,
      norm_sub_norm_le ((control j (k+2)).chi i 2) ((Stage2.history 0 (k+2)).chi i 2)]
  intro d
  cases k with
  | zero => exact seedCap _ _
  | succ n =>
    have lo : depth j + 2*(n:ℤ) < depth (nb i d) := by
      rw [stepDepth]; have := (Dynamic.bounds d).1; omega
    have z := (rimCap j (nb i d) n lo).1
    exact (norm_sub_le _ _).trans
      (by linarith only [z,(hb.radius (n+2) (nb i d)).2])
termination_by k

theorem links (j i : CubicSite) (h : depth j+3 ≤ depth i) (d : C19Neighbor) :
    let x := control j 2
    pullC x i (nb i d) 0 = x.chi (nb i d) 0 * yc (matter2 i 0) (matter2 i 0) ∧
    pullP x i (nb i d) 0 = x.chi (nb i d) 0 * yp (reg2 i 0) (matter2 i 0) := by
  have hb := environment.self_of_nhds.1
  have eq := ahead j i 1 (by omega)
  have lo : depth j < depth (nb i d) := by
    rw [stepDepth]; have := (Dynamic.bounds d).1; omega
  have left : (control j 2).psi (nb i d) = (Stage2.history 0 2).psi (nb i d) :=
    firstMatter (initial exampleLaunch (Real.pi/3) (tandemTip j) 0) hb _ lo
  have a : (Stage2.history 0 2).psi (nb i d) 2 = (Stage2.history 0 2).psi i 2 :=
    sameMatter (nb i d) i
  simp [pullC,pullP,W,adj,wedge,eq.1,eq.2,left,(hb.axis 2 (nb i d)).2.2.1,
    a,yc,yp,matter2,reg2,(hb.axis 2 (nb i d)).2.2.2]
  ring_nf
  trivial

theorem transverse (j i : CubicSite) (h : depth j+3 ≤ depth i) :
    ‖(control j 3).psi i 0‖ ≤ ‖(control j 3).chi i 0‖ / 2 := by
  have hb := environment.self_of_nhds.1
  have a := toAxial (ahead j i 0 (by omega)) (hb.axis 1 i)
  have b := toAxial (ahead j i 1 (by omega)) (hb.axis 2 i)
  have freeq : Stage1.FreelyEvolves Wave.tick (control j) := launched _ _ _ _ _
  obtain ⟨c,p⟩ := forceAtRest freeq 1 i a b
  let A := Dynamic.gain * ∑ d, (c19Weight d:ℂ) * (control j 2).chi (nb i d) 0
  have C : (control j 3).chi i 0 = A * yc (matter2 i 0) (matter2 i 0) := by
    simp only [dc,a.1,sub_zero] at c
    unfold A
    rw [c, mul_assoc,Finset.sum_mul]
    apply congrArg (Dynamic.gain * ·)
    exact Finset.sum_congr rfl fun d _ => by rw [(links j i h d).1,mul_assoc]
  have P : (control j 3).psi i 0 = A * yp (reg2 i 0) (matter2 i 0) := by
    simp only [dp,a.2.2.1,sub_zero] at p
    unfold A
    rw [p, mul_assoc,Finset.sum_mul]
    apply congrArg (Dynamic.gain * ·)
    exact Finset.sum_congr rfl fun d _ => by rw [(links j i h d).2,mul_assoc]
  have y : 1 ≤ ‖yc (matter2 i 0) (matter2 i 0)‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    simp [yc,Complex.mul_re,Complex.mul_im,div_eq_mul_inv]
    nlinarith [sq_nonneg (matter2 i 0).re,sq_nonneg (matter2 i 0).im]
  have z : ‖yp (reg2 i 0) (matter2 i 0)‖ ≤ 1/2 := by
    have cap := mul_le_mul (hb.radius 2 i).2.le (Stability.bathCap 2 i)
      (norm_nonneg _) (by norm_num)
    rw [yp,norm_div,norm_neg,norm_mul,norm_star]
    norm_num
    unfold reg2 matter2
    linarith only [cap]
  rw [P,C,norm_mul A,norm_mul A]
  linarith only [mul_le_mul_of_nonneg_left z (norm_nonneg A),
      mul_le_mul_of_nonneg_left y (norm_nonneg A)]

theorem areaLink {j i : CubicSite} (h : depth j+5 ≤ depth i) (d : C19Neighbor) :
    let x := control j 3
    ‖adj (x.psi i) (W x (nb i d)) 0 / 361‖ ≤
      (136/361) * ‖x.chi (nb i d) 0‖ := by
  let l := nb i d
  have z := deepNeighbor h d
  have a := toAxial (ahead j i 2 (by omega)) (environment.self_of_nhds.1.axis 3 i)
  have p := (rimCap j i 1 (by omega)).2
  obtain ⟨r,u⟩ := rimCap j l 1 (by unfold l; omega)
  have t := transverse j l z
  let x := control j 3
  have b : ‖x.chi l 0 * x.psi l 2 - x.chi l 2 * x.psi l 0‖ ≤ 17 * ‖x.chi l 0‖ := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_mul]
    linarith only [mul_le_mul_of_nonneg_left u (norm_nonneg (x.chi l 0)),
      mul_le_mul r t (norm_nonneg _) (by norm_num)]
  have e : adj (x.psi i) (W x l) 0 =
      -star (x.psi i 2) * (x.chi l 0 * x.psi l 2 - x.chi l 2 * x.psi l 0) := by
    have v : x.psi i 1 = 0 := a.2.2.2
    simp [adj,W,wedge,v]
  change ‖adj (x.psi i) (W x l) 0 / 361‖ ≤ (136/361) * ‖x.chi l 0‖
  rw [e,norm_div,norm_mul,norm_neg,norm_star]
  have k := mul_le_mul p b (norm_nonneg _) (by norm_num)
  norm_num
  linarith only [k]

theorem areaCap {j i : CubicSite} (h : depth j+5 ≤ depth i) :
    ‖areaTerm j i‖ ≤ (136/361) *
      ‖Dynamic.gain * ((totalShape j i:ℂ) * launchGain j)‖ := by
  have p : 0 ≤ totalShape j i :=
    Finset.sum_nonneg fun e _ => mul_nonneg (wPos _).le (positiveShape _ _)
  unfold areaTerm
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p,
    mul_left_comm (136/361:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_sum_le _ _).trans
  rw [totalShape,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (wPos d).le]
  have b := areaLink h d
  change ‖_‖ ≤ (136/361) * ‖launchField j 0 3 (nb i d)‖ at b
  rw [aligned (deepNeighbor h d),norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (positiveShape _ _)] at b
  linarith only [mul_le_mul_of_nonneg_left b (wPos d).le]

end LightDeflection.PulseWake
