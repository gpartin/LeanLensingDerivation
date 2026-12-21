import LightDeflection.ForwardProjection
import LightDeflection.JointStrip
import LightDeflection.EchoAudit
noncomputable section
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1600000

namespace LightDeflection.Ranging
open LightDeflection.Receiver LightDeflection.Matter LightDeflection.Joint

def rate : ℝ := χref / 19

theorem ratePos : 0 < rate := by unfold rate; norm_num

/-- Same reference history for the material probe and for the light shot. -/
theorem backgroundClock (i : CubicSite) (k : ℕ) :
    tickRate (Stage2.history 0) k i = rate := by
  unfold tickRate rate
  rw [(point_histories.self_of_nhds.2 k).2.1 i]
  simp [radius]

theorem uniformWatch (i : CubicSite) (k : ℕ) :
    watch (Stage2.history 0) i k = k * firstGap := by
  simp only [watch,backgroundClock,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  unfold firstGap rate
  ring

theorem agreeBefore (n m : ℕ) (i : CubicSite) :
    (testShot 76 n).time m m = watch (Stage2.history 0) i m := by
  rw [onsetTime,uniformWatch]

/-- Reciprocal travel-time units per depth label, not distance per cube. -/
def unitLength (n : ℕ) := pitchStep n * legTime 76 n / 2
def unitTime (n : ℕ) := pitchStep n * rate

theorem rangeIdentity (n : ℕ) (hn : 0 < n) (u v : ℝ) :
    let p := testShot 76 n
    unitLength n * ((depth (p.station (2*n)):ℝ) - depth (p.station n)) =
      reciprocalTime 76 n u v := by
  intro p
  rw [(reciprocal 76 n u v).2,unitLength]
  have h := (scaledInterval 76 n hn).2.2
  linear_combination (legTime 76 n / 2) * h

theorem rangePositive {n : ℕ} (hn : 0 < n) (h : 0 < legTime 76 n) :
    0 < unitLength n := by unfold unitLength pitchStep PulseSpeed.mesh; positivity

/-- Reflection carries depth labels to lateral labels. No claim that
a source-on ray is a straight line or the pulse has a limiting speed. -/
def reflectAxis (i : CubicSite) : CubicSite := ![i 0,i 1,-i 2]

theorem diagonal (i : CubicSite) : depth (reflectAxis i) = lateral i := by
  simp [reflectAxis,depth,lateral,sub_eq_add_neg]

theorem readAcceleration (n : ℕ) (x : ℕ → ℝ) (k : ℕ) :
    (unitLength n*x (k+2) - 2*(unitLength n*x (k+1)) + unitLength n*x k) /
      (unitTime n * (1/19:ℝ))^2 =
    unitLength n / unitTime n ^ 2 * accel x k := by
  unfold accel Matter.H
  ring

/-- Radius in lateral labels measured from the source in the rest control.
Only apply when the charge center represents an axial slow test body. -/
def baseline (p : Probe) := -(Matter.center p.chart p.patch (p.body 0)
    (Stage2.history 0) p.start)
def massFactor (n : ℕ) (r : ℝ) :=
  (unitLength n * r)^2 * (unitLength n / unitTime n ^ 2)

structure Aligned (a : Sample) (n : ℕ) : Prop where
  refined : 0 < n
  timePos : 0 < legTime 76 n
  chart : a.p.chart = fun i => -(lateral i : ℝ)
  positive : 0 < baseline a.p
  impact : a.impact = unitLength n * a.x.b
  scale : a.massScale = massFactor n (baseline a.p)

theorem uniqueScale (a : Sample) (n : ℕ) (h : Aligned a n) :
    ¬ Aligned (doubleScale a) n := by
  intro g
  have e : 2 * a.massScale = massFactor n (baseline a.p) := g.scale
  linarith only [a.scalePos,h.scale,e]

def measuredMean (a : Sample) (n : ℕ) (s : ℝ) :=
  let p := a.p
  let x := Matter.center p.chart p.patch (p.body s) (Stage2.history s)
  (∑ j ∈ Finset.range p.count,
    (unitLength n*x (p.start+j+2) - 2*(unitLength n*x (p.start+j+1)) +
     unitLength n*x (p.start+j)) / (unitTime n * (1/19:ℝ))^2) / (p.count:ℝ)

theorem meanConversion (a : Sample) (n : ℕ) (s : ℝ) :
    measuredMean a n s = unitLength n / unitTime n ^ 2 * bodyMean a.p s := by
  unfold measuredMean bodyMean
  dsimp only
  simp_rw [readAcceleration]
  rw [← Finset.mul_sum,mul_div_assoc]

theorem calibratedSlope (a : Sample) (n : ℕ) (h : Aligned a n) :
    HasDerivAt (fun s => (unitLength n * baseline a.p)^2 * measuredMean a n s)
      (material a) 0 := by
  simp_rw [meanConversion,material,h.scale,massFactor,mul_assoc]
  exact ((bodySlope a.p a.smoothChange a.smoothAmount).const_mul _).const_mul _

/-- The length unit drops out. The lag of the actual measured pulse remains. -/
theorem reducedMass (a : Sample) (n : ℕ) (h : Aligned a n) :
    a.massScale = unitLength n *
      ((baseline a.p)^2 * (legTime 76 n / rate)^2 / 4) := by
  have p : pitchStep n ≠ 0 := by
    have := h.refined
    unfold pitchStep PulseSpeed.mesh
    positivity
  have r := ratePos.ne'
  rw [h.scale,massFactor,unitTime,unitLength]
  field_simp
  ring

theorem fourTest (a : Sample) (n : ℕ) (h : Aligned a n) (ω : ℝ) :
    optical a ω = 4 * material a ↔
      (a.x.b:ℝ) * lightRate a.x ω a.incoming a.outgoing =
      (baseline a.p)^2 * ((firstGap + lateShift n)/rate)^2 * bodyRate a.p := by
  have p := (rangePositive h.refined h.timePos).ne'
  rw [optical,material,h.impact,reducedMass a n h,splitTime 76 n h.refined,lateShift]
  rw [mul_assoc,show 4 * (unitLength n * ((baseline a.p)^2 *
        ((firstGap + (lag 76 n (2*n) - lag 76 n n))/rate)^2 / 4) * bodyRate a.p) =
      unitLength n * ((baseline a.p)^2 *
        ((firstGap + (lag 76 n (2*n) - lag 76 n n))/rate)^2 * bodyRate a.p) by ring]
  exact mul_right_inj' p


def mirrorLink : C19Neighbor → C19Neighbor :=
  ![0,1,2,3,5,4,6,7,8,9,11,10,13,12,15,14,17,16]

theorem linkTwice : ∀ d, mirrorLink (mirrorLink d) = d := by decide

def mirrorPerm : Equiv.Perm C19Neighbor := ⟨mirrorLink,mirrorLink,linkTwice,linkTwice⟩

theorem axisTwice (i : CubicSite) : reflectAxis (reflectAxis i) = i := by
  funext k
  fin_cases k <;> simp [reflectAxis]

theorem reflectNeighbor (i : CubicSite) (d : C19Neighbor) :
    reflectAxis (nb i d) = nb (reflectAxis i) (mirrorLink d) := by
  have e : ∀ j : C19Neighbor,
      c19Coord 0 j = c19Coord 0 (mirrorLink j) ∧
      c19Coord 1 j = c19Coord 1 (mirrorLink j) ∧
      -(c19Coord 2 j) = c19Coord 2 (mirrorLink j) := by decide
  funext k
  change reflectAxis (fun t => i t + c19Coord t d) k =
    reflectAxis i k + c19Coord k (mirrorLink d)
  fin_cases k <;> simp [reflectAxis,(e d).1,(e d).2.1,(e d).2.2]
  ring

theorem reflectLap (f : CubicSite → C3) (i : CubicSite) :
    lap (f ∘ reflectAxis) i = lap f (reflectAxis i) := by
  have w (d : C19Neighbor) : c19Weight (mirrorLink d) = c19Weight d := by
    have b : ∀ j : C19Neighbor, ((mirrorLink j).val < 6 ↔ j.val < 6) := by decide
    simp [c19Weight,b]
  funext k
  unfold lap scalarC19Laplacian
  apply Fintype.sum_equiv mirrorPerm
  intro d
  simp only [Function.comp_apply,show mirrorPerm d = mirrorLink d by rfl,w,
    ← show nb = infiniteGeometry.neighbor from rfl,reflectNeighbor]

def turn (x : Q) : Q := ⟨x.psi ∘ reflectAxis,x.chi ∘ reflectAxis⟩

theorem fixedControl (k : ℕ) : turn (Stage2.history 0 k) = Stage2.history 0 k := by
  have e := uniformControl k
  have f : ∀ i, (Stage2.history 0 k).psi (reflectAxis i) = (Stage2.history 0 k).psi i :=
    fun i => (e _).1.trans (e _).1.symm
  have g : ∀ i, (Stage2.history 0 k).chi (reflectAxis i) = (Stage2.history 0 k).chi i :=
    fun i => (e _).2.trans (e _).2.symm
  exact congrArg₂ (fun p r => (⟨p,r⟩ : Q)) (funext f) (funext g)

theorem lateralFree {q : History} (h : Stage1.FreelyEvolves Wave.tick q) :
    Stage1.FreelyEvolves Wave.tick (turn ∘ q) := by
  intro n
  have eq (x y : Q) : turn (advance Wave.tick x y) =
      advance Wave.tick (turn x) (turn y) := by
    have hw (i) : lap (W (turn y)) i = lap (W y) (reflectAxis i) := reflectLap (W y) i
    have hc (i) : lap (turn y).chi i = lap y.chi (reflectAxis i) := reflectLap y.chi i
    apply congrArg₂ (fun p r => (⟨p,r⟩ : Q)) <;> funext i
    · rw [hw]; rfl
    · rw [hw,hc]; rfl
  have step : (turn ∘ q) (n+2) = advance Wave.tick ((turn ∘ q) n) ((turn ∘ q) (n+1)) := by
    simp only [Function.comp_apply,forced h n,eq]
  rw [step]
  exact native _ _ _

theorem sameStamp (q : History) (i : CubicSite) (k : ℕ) :
    historyStamp (turn ∘ q) (reflectAxis i) k = historyStamp q i k := by
  change historyStamp q (reflectAxis (reflectAxis i)) k = _
  rw [axisTwice]

theorem sameRange (n : ℕ) (hn : 0 < n) :
    let p := testShot 76 n
    let x := reflectAxis (p.station n)
    let y := reflectAxis (p.station (2*n))
    Stage1.FreelyEvolves Wave.tick (turn ∘ p.run) ∧
    unitLength n * ((lateral y:ℝ) - lateral x) =
      pitchStep n * (historyStamp (turn ∘ p.run) y (76*n) -
        historyStamp (turn ∘ p.run) x (76*n)) := by
  intro p x y
  refine ⟨lateralFree (launched _ _ _ _ _),?_⟩
  unfold x y
  rw [sameStamp,sameStamp,← diagonal,← diagonal (reflectAxis (p.station n)),
      axisTwice,axisTwice]
  exact (rangeIdentity n hn 0 0).trans (reciprocal 76 n 0 0).2

theorem alignSample (a : Sample) (n : ℕ) (hn : 0 < n) (t : 0 < legTime 76 n)
    (chart : a.p.chart = fun i => -(lateral i : ℝ)) (b : 0 < baseline a.p) :
    ∃ p : Sample, Aligned p n ∧ p.x = a.x ∧ p.p = a.p ∧
       (∀ ω, optical p ω = unitLength n * a.x.b *
         lightRate a.x ω a.incoming a.outgoing) := by
  have v := rangePositive hn t
  have w : 0 < unitTime n := mul_pos (by unfold pitchStep PulseSpeed.mesh; positivity) ratePos
  have j : 0 < (a.x.b:ℝ) := by exact_mod_cast a.positiveImpact
  let p : Sample := {a with impact := unitLength n * a.x.b,
                            massScale := massFactor n (baseline a.p),
                            impactPos := mul_pos v j, scalePos := by unfold massFactor; positivity}
  exact ⟨p,⟨hn,t,chart,b,rfl,rfl⟩,rfl,rfl,fun _ => rfl⟩


theorem timeRatio (n : ℕ) (hn : 0 < n) :
    unitLength n / unitTime n = legTime 76 n / (2 * rate) := by
  have p : pitchStep n ≠ 0 := by unfold pitchStep PulseSpeed.mesh; positivity
  unfold unitLength unitTime
  have r := ratePos.ne'
  field_simp

theorem stableScale (s : stableTicks) (o : orderedTicks) :
    ∃ l : ℝ, 0 < l ∧ Tendsto (fun n => unitLength n / unitTime n) atTop (𝓝 l) := by
  obtain ⟨b,hb,g⟩ := o
  obtain ⟨d,hd⟩ := shiftLimit s
  have low : -b ≤ d := by
    apply ge_of_tendsto hd
    filter_upwards [eventually_gt_atTop (0:ℕ),g] with n hn u
    linarith only [u,(ordering n hn).1]
  have t : 0 < firstGap + d := by linarith only [hb,low]
  have h := (positiveLimit 76 hd (by linarith only [t])).1
  refine ⟨_,div_pos t (mul_pos (by norm_num : (0:ℝ) < 2) ratePos),?_⟩
  apply (h.div_const (2 * rate)).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact (timeRatio n hn).symm


/-- Even if both light ranges and clocks change with source strength,
a static first-order range distortion cancels on an exactly resting control. -/
theorem staticReading (n : ℕ) (x : ℝ → ℕ → ℝ) (u : ℕ → ℝ)
    (delay : ℝ → ℝ → ℝ) (tick : ℝ → ℝ) (k : ℕ)
    (ht : DifferentiableAt ℝ tick 0) (nz : tick 0 ≠ 0)
    (clock : tick 0 = unitTime n * (1/19:ℝ))
    (hx : ∀ j ≤ 2, HasDerivAt (fun s => x s (k+j)) (u (k+j)) 0)
    (rest : x 0 (k+2) = x 0 k ∧ x 0 (k+1) = x 0 k)
    (hd : ∀ j ≤ 2, ContinuousAt (fun s => delay s (x s (k+j))) 0) :
    HasDerivAt (Shortcuts.reading
      (fun s j => Shortcuts.echo (unitLength n)⁻¹ delay s (x s j)) k tick)
      (unitLength n / unitTime n ^ 2 * accel u k) 0 := by
  have r := Shortcuts.echoAcceleration (unitLength n)⁻¹ delay x u k tick ht nz hx
    (by rw [rest.1,rest.2]; ring) hd
  rw [rest.1,rest.2,clock,div_inv_eq_mul] at r
  rw [← readAcceleration]
  convert r using 1
  ring

end LightDeflection.Ranging
