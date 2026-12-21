import LightDeflection.SharedRange
import LightDeflection.PairLedger
noncomputable section
namespace LightDeflection.Joint
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Matter
open LightDeflection.Ranging LightDeflection.Receiver
set_option maxHeartbeats 1800000

/-- Both records include the C19 weights already. -/
abbrev AngularRow := C19Neighbor → ℝ
def projectRow (f : AngularRow) := ∑ d, sideways d * f d

theorem projectSub (f g : AngularRow) :
    projectRow (fun d => f d - g d) = projectRow f - projectRow g := by
  simp only [projectRow,mul_sub,Finset.sum_sub_distrib]

theorem projectScale (r : ℝ) (f : AngularRow) :
    projectRow (fun d => r * f d) = r * projectRow f := by
  simp only [projectRow,Finset.mul_sum,mul_left_comm r]

theorem projectDiv (f : AngularRow) (r : ℝ) :
    projectRow (fun d => f d / r) = projectRow f / r := by
  simp only [projectRow,Finset.sum_div,mul_div_assoc]

theorem projectFlip (f : AngularRow) :
    projectRow (fun d => f (flipDir d)) = -projectRow f := by
  unfold projectRow
  conv_rhs => rw [← Equiv.sum_comp flipDir (fun d => sideways d * f d)]
  simp only [Links.sideFlip, neg_mul,Finset.sum_neg_distrib,neg_neg]

theorem removeEven (f e : AngularRow) (h : ∀ d, e (flipDir d) = e d) :
    projectRow (fun d => f d - e d) = projectRow f := by
  have z := projectFlip e
  simp only [h] at z
  rw [projectSub]
  linarith only [z]

/-- Four directions vanish. The other fourteen contribute seven signed
differences, with the 15/16 pair spanning two lateral labels. -/
def seven (f : AngularRow) :=
  (f 4 - f 2) + (f 3 - f 5) + (f 6 - f 10) + (f 11 - f 7) +
  (f 8 - f 12) + (f 13 - f 9) + 2 * (f 15 - f 16)

theorem sevenExact (f : AngularRow) : projectRow f = seven f := by
  norm_num [projectRow,seven,sideways,C19Neighbor,Fin.sum_univ_succ,c19Coord]
  ring

/-- The source changes the axial preparation, but the launched transverse
amplitudes agree on both initial layers. -/
theorem sameSeed (r : Run) (s : ℝ) (i : CubicSite) :
    Carrier.amp (lit r s) 0 i = Carrier.amp (lit r 0) 0 i ∧
    Carrier.amp (lit r s) 1 i = Carrier.amp (lit r 0) 1 i := by
  by_cases h : depth i ≤ r.c
  · simp [Carrier.amp,lit,packet,cross,evolve,Dynamic.join,h]
  · simp [Carrier.amp,lit,packet,cross,evolve,Dynamic.join,h,(gravityAxial s 0 i).1,
      (gravityAxial s 1 i).1,(gravityAxial 0 0 i).1,(gravityAxial 0 1 i).1]

theorem sameEnergy (r : Run) (s : ℝ) (i : CubicSite) :
    Carrier.energy (lit r s) 0 i = Carrier.energy (lit r 0) 0 i := by
  simp only [Carrier.energy,zero_add,(sameSeed r s _).1,(sameSeed r s _).2]

variable {x : Shot} (u : Span x)
def stripCells := strip (reach x.j.A (x.N+1)) u.lo u.hi
def rayRow (s : ℝ) (d : C19Neighbor) :=
  ∑ i ∈ stripCells u, Carrier.across x.j s x.N i d

def stock (x : Shot) (s : ℝ) (i : CubicSite) :=
  Carrier.energy (lit x.j s) x.N i - Carrier.energy (lit x.j 0) 0 i -
  Carrier.work x.j s x.N i

def inventory (s : ℝ) :=
  ∑ i ∈ stripCells u, (arm x.b i - centerAt x u.lo s) * stock x s i

theorem stripSplit (s : ℝ) :
    stripSignal u s = inventory u s - projectRow (rayRow u s)/2 := by
  rw [stripWork,Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_comm]
  simp only [inventory,stock,stripCells,projectRow,rayRow,Finset.mul_sum,sameEnergy x.j s]

def lightChannels (s : ℝ) (d : C19Neighbor) :=
  (rayRow u s d - rayRow u 0 d) / stripScale u
def storedChange (s : ℝ) :=
  (inventory u s - inventory u 0) / stripScale u

theorem lightSplit (s : ℝ) :
    stripRead u s = storedChange u s - projectRow (lightChannels u s)/2 := by
  have z : stripSignal u 0 = 0 := by
    simp only [(stripCentered u).self_of_nhds,centerZero,sub_self,zero_mul]
  rw [stripSplit] at z
  unfold lightChannels storedChange stripRead
  rw [projectDiv,projectSub,stripSplit,sub_eq_zero.mp z]
  ring

theorem centerCorrection (s : ℝ) :
    inventory u s - inventory u 0 =
      (∑ i ∈ stripCells u, arm x.b i * (Carrier.energy (lit x.j s) x.N i -
        Carrier.energy (lit x.j 0) x.N i - (Carrier.work x.j s x.N i - Carrier.work x.j 0 x.N i))) -
      centerAt x u.lo s * ∑ i ∈ stripCells u, stock x s i := by
  rw [inventory,inventory,centerZero,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by unfold stock; ring

/-- Use a common envelope at the two times. bodyVelocity includes the
support argument that justifies both endpoint sums on this envelope. -/
def bodyCells (p : Probe) := reach p.patch (p.start+p.count+1)

def areaRow (p : Probe) (s : ℝ) (k : ℕ) (d : C19Neighbor) :=
  ∑ i ∈ bodyCells p, c19Weight d * Matter.flow (p.body s (k+1)) i (nb i d)

theorem areaFormula (p : Probe) (s : ℝ) (k : ℕ) (d : C19Neighbor) :
    areaRow p s k d = ∑ i ∈ bodyCells p, c19Weight d *
      (-(1/361:ℝ) * ∑ j, (star (W (p.body s (k+1)) i j)*W (p.body s (k+1)) (nb i d) j).im) := by
  simp only [areaRow,flowArea]

def bodyChannels (p : Probe) (s : ℝ) (d : C19Neighbor) :=
  areaRow p s (p.start+p.count) d - areaRow p s p.start d

theorem driftRow (p : Probe) (s : ℝ) (k : ℕ)
    (chart : p.chart = fun i => -(lateral i : ℝ)) :
    Matter.drift (bodyCells p) p.chart (p.body s (k+1)) = projectRow (areaRow p s k) := by
  have e (i : CubicSite) (d : C19Neighbor) : p.chart (nb i d) - p.chart i = sideways d := by
    rw [chart,armStep 0 i d,arm,arm]; ring
  rw [Matter.drift,Finset.sum_comm]
  simp only [e,projectRow,areaRow,Finset.mul_sum,mul_assoc]

theorem motionRowExact (p : Probe) (s : ℝ)
    (h : Dressed (p.body s) (Stage2.history s) p.patch)
    (chart : p.chart = fun i => -(lateral i : ℝ)) (k : ℕ) (le : k ≤ p.start+p.count) :
    motionStep p.patch p.chart (p.body s) (Stage2.history s) k =
      (1/19) * projectRow (areaRow p s k) / totalCharge p s := by
  have cover : reach p.patch (k+1) ⊆ bodyCells p := reachMono p.patch (show k+1 ≤ p.start+p.count+1 by omega)
  rw [probeStep h,bodyVelocity h cover,driftRow _ _ _ chart]
  rfl

theorem endpointRow (p : Probe) (s : ℝ)
    (h : Dressed (p.body s) (Stage2.history s) p.patch)
    (chart : p.chart = fun i => -(lateral i : ℝ)) :
    ends p s = (19 / (p.count:ℝ)) * projectRow (bodyChannels p s) / totalCharge p s := by
  unfold ends endpointChange bodyChannels
  rw [motionRowExact p s h chart _ le_rfl,motionRowExact p s h chart _ (by omega),
    projectSub,Matter.H]
  ring

def correctedBody (p : Probe) (s : ℝ) (d : C19Neighbor) :=
  19 / (p.count:ℝ) / totalCharge p 0 *
    (bodyChannels p s d - totalCharge p s / totalCharge p 0 * bodyChannels p 0 d)

theorem correctedExact (a : Sample) (chart : a.p.chart = fun i => -(lateral i : ℝ)) :
    bodyRead a =ᶠ[𝓝 0] fun s => projectRow (correctedBody a.p s) := by
  filter_upwards [bodyReadExact a,matchMean a.p,a.p.valid] with s h m v
  have z : totalCharge a.p s ≠ 0 := v.2
  have l := a.p.valid.self_of_nhds
  rw [h,m,(matchMean a.p).self_of_nhds,endpointRow _ _ v.1 chart,endpointRow _ _ l.1 chart]
  unfold correctedBody
  rw [projectScale,projectSub,projectScale]
  have y : totalCharge a.p 0 ≠ 0 := l.2
  field_simp

def massWeight (a : Sample) (n : ℕ) :=
  (Ranging.baseline a.p)^2 * (legTime 76 n / rate)^2 / 4

def opticalRow (a : Sample) (s : ℝ) (d : C19Neighbor) :=
  lightChannels a.outgoing s d - lightChannels a.incoming s d

def jointRow (a : Sample) (n : ℕ) (c s : ℝ) (d : C19Neighbor) :=
  (a.x.b:ℝ)/2 * opticalRow a s d + c * massWeight a n * correctedBody a.p s d

def stockSignal (a : Sample) (s : ℝ) :=
  (a.x.b:ℝ) * (storedChange a.outgoing s - storedChange a.incoming s)

theorem jointProjection (a : Sample) (n : ℕ) (c s : ℝ) :
    seven (jointRow a n c s) =
    (a.x.b:ℝ)/2 * (projectRow (lightChannels a.outgoing s) -
    projectRow (lightChannels a.incoming s)) +
    c * massWeight a n * projectRow (correctedBody a.p s) := by
  have add (f g : AngularRow) :
      projectRow (fun d => f d + g d) = projectRow f + projectRow g := by
    simp only [projectRow,mul_add,Finset.sum_add_distrib]
  rw [← sevenExact]
  unfold jointRow opticalRow
  rw [add,projectScale,projectScale,projectSub]

/-- The two histories share a projection, without identifying their currents. -/
theorem jointExpansion (a : Sample) (n : ℕ) (h : Aligned a n) (c : ℝ) :
    pairedRead a c =ᶠ[𝓝 0] fun s =>
      unitLength n * (stockSignal a s - seven (jointRow a n c s)) := by
  filter_upwards [correctedExact a h.chart] with s b
  change bodyRead a s = projectRow (correctedBody a.p s) at b
  rw [pairedRead,b,lightSplit,lightSplit,jointProjection,h.impact,reducedMass a n h]
  unfold stockSignal massWeight
  ring

def combinedSlope (a : Sample) (n : ℕ) (c g s : ℝ) :=
  g * unitLength n * (stockSignal a s / s -
    seven (fun d => jointRow a n c s d / s))

theorem nativeCombined (a : Sample) (n : ℕ) (h : Aligned a n) (c g ω : ℝ) :
    Tendsto (combinedSlope a n c g) (𝓝[≠] 0)
      (𝓝 (g * (optical a ω - c * material a))) := by
  apply ((nativeResponse a c ω).const_mul g).congr'
  filter_upwards [(jointExpansion a n h c).filter_mono nhdsWithin_le_nhds] with s e
  change pairedRead a c s = unitLength n * (stockSignal a s - seven (jointRow a n c s)) at e
  simp only [combinedSlope,e,← sevenExact,projectDiv]
  ring

theorem discardSymmetric (a : Sample) (n : ℕ) (c g s : ℝ) (e : AngularRow)
    (sym : ∀ d, e (flipDir d) = e d) :
    combinedSlope a n c g s = g * unitLength n * (stockSignal a s / s -
      seven (fun d => jointRow a n c s d / s - e d)) := by
  rw [combinedSlope,← sevenExact,← sevenExact,removeEven _ e sym]

def areaPhase (p : Probe) (s : ℝ) (k : ℕ) (d : C19Neighbor) :=
  ∑ i ∈ bodyCells p, c19Weight d *
    ∑ j, phaseLink (W (p.body s (k+1)) i j) (W (p.body s (k+1)) (nb i d) j)

def phaseChange (p : Probe) (s : ℝ) (d : C19Neighbor) :=
  areaPhase p s (p.start+p.count) d - areaPhase p s p.start d

def phaseResponse (p : Probe) (s : ℝ) (d : C19Neighbor) :=
  phaseChange p s d - totalCharge p s / totalCharge p 0 * phaseChange p 0 d

theorem areaPhaseExact (p : Probe) (s : ℝ) (k : ℕ) (d : C19Neighbor) :
    areaRow p s k d = -(1/361) * areaPhase p s k d := by
  rw [areaFormula,areaPhase,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold phaseLink
  ring

theorem phaseCoefficient (p : Probe) (s : ℝ) (d : C19Neighbor) :
    correctedBody p s d = -(1/19) / (p.count:ℝ) / totalCharge p 0 * phaseResponse p s d := by
  simp only [correctedBody,bodyChannels,areaPhaseExact,phaseResponse,phaseChange]
  ring

/-- Retain the terminal boundary term. The initial two layers cancel. -/
def beamEnd (r : Run) (s : ℝ) (N : ℕ) (i : CubicSite) (d : C19Neighbor) :=
  let v := fun k => Carrier.amp (lit r s) k i
  let w := fun k => Carrier.amp (lit r s) k (nb i d)
  (∑ k ∈ Finset.range N, crossTerm 0 (v k) (v (k+1)) (v (k+2)) (w k) (w (k+1)) (w (k+2))) +
    sideBand v w N

theorem beamChange (r : Run) (s : ℝ) (N : ℕ) (i : CubicSite) (d : C19Neighbor) :
    Carrier.across r s N i d - Carrier.across r 0 N i d =
    c19Weight d * (beamEnd r s N i d - beamEnd r 0 N i d) := by
  rw [acrossEq 0,acrossEq 0]
  have z : sideBand (fun k => Carrier.amp (lit r s) k i)
        (fun k => Carrier.amp (lit r s) k (nb i d)) 0 =
      sideBand (fun k => Carrier.amp (lit r 0) k i)
        (fun k => Carrier.amp (lit r 0) k (nb i d)) 0 := by
    simp only [sideBand,zero_add,(sameSeed r s _).1,(sameSeed r s _).2]
  simp only [linkRecord,integrated,beamEnd,z,zero_mul,zero_add]
  ring

def beamResponse (s : ℝ) (d : C19Neighbor) :=
  (∑ i ∈ stripCells u, c19Weight d *
    (beamEnd x.j s x.N i d - beamEnd x.j 0 x.N i d)) / stripScale u

theorem beamExact (s : ℝ) (d : C19Neighbor) : lightChannels u s d = beamResponse u s d := by
  simp only [lightChannels,rayRow,← Finset.sum_sub_distrib,beamChange,beamResponse]

theorem channelCoefficient (a : Sample) (n : ℕ) (c s : ℝ) (d : C19Neighbor) :
    jointRow a n c s d =
      (a.x.b:ℝ)/2 * (beamResponse a.outgoing s d - beamResponse a.incoming s d) -
      (c/4) * (Ranging.baseline a.p)^2 * (legTime 76 n / rate)^2 /
        (19 * (a.p.count:ℝ) * totalCharge a.p 0) * phaseResponse a.p s d := by
  rw [jointRow,opticalRow,phaseCoefficient,beamExact,beamExact,massWeight]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem signedBound (a : Sample) (n : ℕ) (h : Aligned a n) (c g ω E : ℝ)
    (budget : ∀ᶠ s in 𝓝[≠] (0:ℝ), |combinedSlope a n c g s| ≤ E) :
    |g * (optical a ω - c * material a)| ≤ E :=
  le_of_tendsto (nativeCombined a n h c g ω).abs budget

theorem ratioError (a : Sample) (n : ℕ) (h : Aligned a n) (c g ω E : ℝ)
    {k : ℝ} (hk : 0 < k) (cal : k ≤ g * material a)
    (budget : ∀ᶠ s in 𝓝[≠] (0:ℝ), |combinedSlope a n c g s| ≤ E) :
    |optical a ω / material a - c| ≤ E / k := by
  have t := signedBound a n h c g ω E budget
  have p := hk.trans_le cal
  have m := (mul_ne_zero_iff.mp p.ne').2
  rw [le_div_iff₀ hk]
  apply le_trans (mul_le_mul_of_nonneg_left cal (abs_nonneg _))
  rw [← abs_of_pos p,← abs_mul,show (optical a ω / material a - c) * (g * material a) =
      g * (optical a ω - c * material a) by field_simp]
  exact t

end LightDeflection.Joint
