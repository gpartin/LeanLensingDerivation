import LightDeflection.PulseInteractions
noncomputable section
namespace LightDeflection.PulseRatio
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.PulseFront (screen power reading tip)
open LightDeflection.PulseRecord (stored entering spring)
open LightDeflection.PulseSlice (forwardRatio)
open LightDeflection.Joint
set_option maxHeartbeats 350000

/-- Unweighted power at one depth on the screen of the complete record. -/
def energy (j : CubicSite) (m : ℕ) (k : ℤ) :=
  ∑ i ∈ screen j 3, if depth i = depth j+k then power j m 0 i else 0

theorem energyPos (j : CubicSite) (m : ℕ) (k : ℤ) : 0 ≤ energy j m k :=
  Finset.sum_nonneg fun _ _ => ite_nonneg (Complex.normSq_nonneg _) le_rfl

theorem offPower (j i : CubicSite) (m : ℕ) (off : i ∉ reach (tandem j) m) :
    power j m 0 i = 0 := by
  have z : launchField j 0 (m+1) i = 0 :=
    (Carrier.silent (setup j) 0 (N:=m) off m le_rfl).2
  simp [power,z]

theorem weights (i : CubicSite) (t : ℤ) (r : ℝ) :
    (∑ d, if t ≤ depth (nb i d) ∧ depth i < t then c19Weight d * r else 0) =
    (if depth i = t-2 then r else 0) + 9 * (if depth i = t-1 then r else 0) := by
  let f := fun z : ℤ => if t ≤ z ∧ depth i < t then r else 0
  have q := Receiver.layerSum f i
  simp only [f,mul_ite,mul_zero] at q
  rw [q]
  split_ifs <;> first | omega | ring

def caught (j : CubicSite) (m : ℕ) (t : ℤ) :=
  ∑ i ∈ screen j 3, if t ≤ depth i then
    ∑ d ∈ entering i t, c19Weight d * power j m 0 (nb i d) else 0

theorem crossing (j : CubicSite) (m : ℕ) (hm : m ≤ 3) (k : ℤ) :
    caught j m (depth j+k) = energy j m (k-2) + 9*energy j m (k-1) := by
  let t := depth j+k
  let f : Flyby.Bond := fun i d => if t ≤ depth i ∧ depth (nb i d) < t then
      c19Weight d * power j m 0 (nb i d) else 0
  have a (i d) (h : nb i d ∉ screen j 3) : f i d = 0 := by
    have z : nb i d ∉ reach (tandem j) m := fun p => h (reachMono _ (by omega) p)
    simp [f,offPower _ _ _ z]
  have b (i d) (h : i ∉ screen j 3) : f i d = 0 := by
    have z : nb i d ∉ reach (tandem j) m := fun p => around h d (reachMono _ hm p)
    simp [f,offPower _ _ _ z]
  have r : caught j m t = ∑ i ∈ screen j 3, ∑ d, f i d := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : t ≤ depth i <;> simp [entering,Finset.sum_filter,f,h]
  rw [r,reverseWhole _ _ a b,energy,energy,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [f,reverseSite,weightBack]
  rw [weights]
  simp only [t,add_sub_assoc]

theorem oldRead (j : CubicSite) (k : ℤ) (h : 5 ≤ k) :
    4 * reading j 2 0 (depth j+k) mass = energy j 2 (k-2) + 9*energy j 2 (k-1) := by
  let t := depth j+k
  rw [← crossing j 2 (by decide),PulseFront.atFront j 1 0 t (by norm_num [t,tip];omega)]
  have up : screen j 2 ⊆ screen j 3 := reachMono _ (by decide)
  let f (i : CubicSite) := if t ≤ depth i then
    ∑ d ∈ entering i t, c19Weight d * power j 2 0 (nb i d) else 0
  have eq : caught j 2 t = ∑ i ∈ screen j 2, f i := by
    symm
    apply Finset.sum_subset up
    intro i _ off
    have a : i ∉ expand (reach (tandem j) 2) := off
    have z (d : C19Neighbor) := offPower j _ 2 (around a d)
    simp [f,z]
  rw [eq,PulseFront.lastPlane,Flyby.plane,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : t ≤ depth i
  · simp only [f,hi,ite_true,entering,Finset.sum_filter,true_and,mass,one_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    split <;> ring
  · simp [f,hi]

def flow (j : CubicSite) (k : ℤ) (i : CubicSite) :=
  ∑ d ∈ entering i (depth j+k), Carrier.flow (lit (setup j) 0) 2 i d

theorem nextRead (j : CubicSite) (k : ℤ) :
    reading j 3 0 (depth j+k) mass = reading j 2 0 (depth j+k) mass +
    ∑ i ∈ screen j 3, if depth j+k ≤ depth i then flow j k i else 0 := by
  rw [PulseRecord.extend j 2,Flyby.plane]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : depth j+k ≤ depth i <;> simp [h,flow,entering,mass,Finset.sum_filter]

theorem nearLower (j : CubicSite) :
    energy j 2 3 + 9*energy j 2 4 + (energy j 3 3 + 9*energy j 3 4) +
      156*energy j 3 5 ≤ 4*reading j 3 0 (depth j+5) mass := by
  have v := crossing j 3 le_rfl 5
  norm_num at v
  rw [nextRead,mul_add,oldRead j 5 le_rfl,← v,add_assoc]
  norm_num
  unfold caught energy
  rw [Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : depth j+5 ≤ depth i
  · rw [ite_eq_left h,ite_eq_left h]
    have a := PulseRecord.lower j i (m:=2) (by decide) 0 (depth j+5)
      (by norm_num [tip]) h (PulseRecord.absorption j i h)
    change stored j i 2 0 (depth j+5) + 156 * _ ≤ 4 * flow j 5 i
    change stored j i 2 0 (depth j+5)/4 + 313/8 * power j 3 0 i ≤ flow j 5 i at a
    have p : 0 ≤ power j 3 0 i := Complex.normSq_nonneg _
    split <;> linarith only [a,p]
  · simp [h,show depth i ≠ depth j+5 by omega]

theorem late (j i : CubicSite) (h : depth j+4 < depth i) :
    launchField j 0 3 i = 0 :=
  (PulseFront.outside j i 2 0 (by have := abs_nonneg (lateral i-lateral j); norm_num [tip];omega) 2 le_rfl).2

theorem lastSpring (j i : CubicSite) (h : depth j+6 ≤ depth i) :
    spring j i 2 0 = Dynamic.gain * launchField j 0 3 (back i) := by
  rw [PulseRecord.spring,Finset.sum_eq_single (14:C19Neighbor)]
  · rw [show c19Weight 14 = 1 by norm_num [c19Weight],Complex.ofReal_one,one_mul];rfl
  · intro d _ hd
    have a : depth j+4 < depth (nb i d) := by
      rw [stepDepth]; have := (Dynamic.bounds d).2.2 hd;omega
    rw [show (2:ℕ)+1=3 by rfl,late j _ a,mul_zero]
  · simp

theorem endCost (j i : CubicSite) (h : depth j+6 ≤ depth i) :
    4 * flow j 6 i ≤ stored j i 2 0 (depth j+6) + (8/361)*power j 2 0 (back i) := by
  let v := spring j i 2 0
  let w := launchField j 0 4 i
  have a := PulseRecord.row j i (m:=2) (by decide) 0 (depth j+6) (by norm_num [tip]) h
  change 4*flow j 6 i = stored j i 2 0 (depth j+6) + 361*dotR v w -
    PulseRecord.weight i (depth j+6)*Complex.normSq w at a
  have b : ‖v-w‖ ≤ ‖v‖ := PulseRecord.absorption j i (by omega)
  have c : ‖w‖ ≤ 2 * ‖v‖ := by linarith only [b,norm_sub_norm_le w v,norm_sub_rev w v]
  have d := (le_abs_self _).trans (PulseInteractions.absolute v w)
  have k : ‖v‖^2 = (2/361)^2 * power j 2 0 (back i) := by
    rw [show v = _ from lastSpring j i h,norm_mul,gainNorm,mul_pow,power,
      Complex.normSq_eq_norm_sq]
  have p : 0 ≤ PulseRecord.weight i (depth j+6) := Finset.sum_nonneg fun d _ => (wPos d).le
  linarith only [a,d,mul_le_mul_of_nonneg_left c (norm_nonneg v),k,
    mul_nonneg p (Complex.normSq_nonneg w)]

attribute [local irreducible] PulseFront.power nose PulseFront.screen

theorem tipEnergy (j : CubicSite) :
    energy j 2 4 = power j 2 0 (nose j 2) ∧ 0 < power j 2 0 (nose j 2) := by
  obtain ⟨i,im,hi,ip⟩ := PulseRecord.witness j 2
  have mem : i ∈ reach (tandem j) 2 := by
    by_contra e; rw [offPower _ _ _ e] at ip; exact lt_irrefl _ ip
  have z := outermost j 2 mem hi.ge
  rw [z] at mem ip
  have a : nose j 2 ∈ screen j 3 := by
    unfold PulseFront.screen
    exact reachMono _ (by decide : 2 ≤ 3+1) mem
  refine ⟨?_,ip⟩
  rw [energy,Finset.sum_eq_single (nose j 2)]
  · rw [ite_eq_left (show depth (nose j 2) = depth j+4 by norm_num [atDepth])]
  · intro l _ ne
    split
    · next e => exact offPower j l 2 (fun r => ne (outermost j 2 r (by norm_num;omega)))
    · rfl
  · exact fun h => (h a).elim

theorem tipBound (j : CubicSite) :
    (∑ i ∈ screen j 3, if depth j+6 ≤ depth i then power j 2 0 (back i) else 0) ≤
    energy j 2 4 := by
  obtain ⟨i,im,hi,ip⟩ := PulseRecord.witness j 3
  have m : i ∈ reach (tandem j) 3 := by
    by_contra e; rw [offPower _ _ _ e] at ip; exact lt_irrefl _ ip
  rw [outermost j 3 m hi.ge] at im
  rw [(tipEnergy j).1,Finset.sum_eq_single (nose j 3)]
  · have r : back (nose j 3) = nose j 2 := by rw [show nose j 3 = lead (nose j 2) from nextNose j 2]; exact reverseSite _ 17
    rw [r,ite_eq_left (by norm_num [atDepth])]
  · intro i _ ne
    split
    · next h =>
      apply offPower
      intro e
      have b := outermost j 2 e (by rw [retreat];norm_num;omega)
      apply ne
      rw [show nose j 3 = lead (nose j 2) from nextNose j 2,← b]
      exact (reverseSite i 14).symm
    · rfl
  · exact fun e => (e im).elim

theorem farUpper (j : CubicSite) :
    4 * reading j 3 0 (depth j+6) mass ≤ energy j 2 4 + (energy j 3 4 + 9*energy j 3 5)
      + (8/361)*energy j 2 4 := by
  have v := crossing j 3 le_rfl 6
  norm_num at v
  have z : energy j 2 5 = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    split
    · next h =>
      unfold power
      change Complex.normSq (launchField j 0 3 i) = 0
      rw [late j i (by omega),map_zero]
    · rfl
  rw [nextRead,mul_add,oldRead j 6 (by decide)]
  norm_num
  rw [z,mul_zero,add_zero,add_assoc,← v]
  apply add_le_add_right
  have t := mul_le_mul_of_nonneg_left (tipBound j) (by norm_num : (0:ℝ) ≤ 8/361)
  apply le_trans _ (add_le_add le_rfl t)
  unfold caught
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  split
  · next h => exact endCost j i h
  · simp

theorem flank (j : CubicSite) :
    16 * energy j 2 4 ≤ energy j 2 3 := by
  let i := endSite j 2
  have h : depth i = depth j + 3 := endDepth j (by decide : rise 2 = 1)
  have b : back i = nb j 2 := by
    rw [show back i = nb (nb (lead j) 2) 14 from rfl,commuteStep,
      show nb (lead j) 14 = j from reverseSite j 17]
  have g : 2 ≤ rayWeight j (back i) := by
    rw [b,rayWeight]
    have r : nb (nb j 2) 3 = j := reverseSite j 2
    have t : (if nb (nb j 2) 3 = j then c19Weight 3 else 0) = 2 := by
      rw [ite_eq_left r];norm_num [c19Weight]
    rw [← t]
    exact Finset.single_le_sum (f:=fun d => if nb (nb j 2) d = j then c19Weight d else 0)
      (fun d _ => by split; exact (wPos d).le;exact le_rfl) (Finset.mem_univ 3)
  have u : PulseWake.shape j (nose j 2) = PulseSlice.factor := by
    have v : back (nose j 2) = lead j := by unfold nose; exact reverseSite (lead j) 17
    rw [PulseSlice.longOnly j _ (by norm_num [atDepth]),v,
      PulseSlice.ray j _ (by rw [leadDepth]),ite_eq_left (show back (lead j) = j from reverseSite j 17),
      one_mul]
  have s : 4 * PulseWake.shape j (nose j 2) ≤ PulseWake.shape j i := by
    have f : 0 ≤ PulseSlice.factor := by linarith only [PulseRegulation.factorBounds.1]
    rw [u,PulseSlice.orders j i h]
    linarith only [mul_le_mul_of_nonneg_right g f]
  have p : 16 * power j 2 0 (nose j 2) ≤ power j 2 0 i := by
    have a (l : CubicSite) (d : depth j+3 ≤ depth l) :
        power j 2 0 l = (PulseWake.shape j l)^2 * Complex.normSq (launchGain j) := by
      unfold power
      change Complex.normSq (launchField j 0 3 l) = _
      rw [PulseWake.aligned d,map_mul,Complex.normSq_ofReal];ring
    rw [a _ (by norm_num [atDepth]),a _ h.ge]
    have q := pow_le_pow_left₀ (mul_nonneg (by norm_num) (PulseWake.positiveShape _ _)) s 2
    linarith only [mul_le_mul_of_nonneg_right q (Complex.normSq_nonneg (launchGain j))]
  have mem : i ∈ screen j 3 := by
    by_contra e
    have z := offPower j i 2 (fun m => e (by unfold PulseFront.screen;exact reachMono _ (by decide : 2 ≤ 3+1) m))
    linarith only [p,z,(tipEnergy j).2]
  rw [(tipEnergy j).1]
  apply p.trans
  unfold energy
  apply le_trans _ (Finset.single_le_sum (fun l _ => ite_nonneg (show 0 ≤ power j 2 0 l by unfold power;exact Complex.normSq_nonneg _) le_rfl) mem)
  rw [ite_eq_left h]

theorem ratio (j : CubicSite) : 9 < forwardRatio j := by
  have pos : 0 < reading j 3 0 (depth j+6) mass := (PulseRecord.span j).leave
  rw [PulseSlice.forwardRatio,lt_div_iff₀ pos]
  have p : 0 < energy j 2 4 := (tipEnergy j).1.symm ▸ (tipEnergy j).2
  linarith only [p,nearLower j,farUpper j,flank j,energyPos j 3 3,energyPos j 3 5]

open LightDeflection.PulseWake (control)
open LightDeflection.PulseOverlap (signal z incident transverse)
open LightDeflection.PulseInteractions (pool pairTerm)
open LightDeflection.PulseSlice (inside old)

theorem middleWeight (j : CubicSite) : 9 - forwardRatio j < 0 :=
  sub_neg.mpr (ratio j)

theorem deviation (j i : CubicSite) (h : depth i = depth j+5) :
    ‖transverse j i 0‖ ≤ (62/361)*(3/361)*‖z j i‖ := by
  have b : ‖(control j 3).psi i 2‖ ≤ 8 := by
    rw [(PulseRegulation.axis j i (by omega)).1]
    exact Stability.bathCap 3 i
  have e : transverse j i 0 = Dynamic.gain *
      (star ((control j 3).psi i 2) * pool (pairTerm (control j 3)) i /361) := by
    simp only [transverse,pool,pairTerm,PulseWake.control]
    apply congrArg (Dynamic.gain * ·)
    rw [Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro d _
    ring
  rw [e,norm_mul,gainNorm,norm_div,norm_mul,norm_star,
    show ‖(361:ℂ)‖ = (361:ℝ) by norm_num]
  linarith only [mul_le_mul b (PulseInteractions.poolBound j i h) (norm_nonneg _)
    (by norm_num),norm_nonneg (z j i)]

theorem projection (j i : CubicSite) (hj : 0 < lateral j) (h : depth i = depth j+5) :
    (579/361)*(3/361)*PulseOverlap.along j i ≤ PulseOverlap.seen j i ∧
    PulseOverlap.seen j i ≤ (206/361)*(3/361)*PulseOverlap.along j i := by
  have a := PulseOverlap.alignment j i hj
  have c : |dotR (transverse j i 0) (signal j i)| ≤
      (155/361)*(3/361)*|dotR (z j i) (signal j i)| := by
    linarith only [PulseInteractions.absolute (transverse j i 0) (signal j i),
      mul_le_mul_of_nonneg_right (deviation j i h) (norm_nonneg (signal j i)),a.2]
  have d := mul_le_mul_of_nonneg_left c (abs_nonneg (arm (lateral j) i))
  rw [← abs_mul,mul_left_comm,← abs_mul,abs_of_nonpos a.1] at d
  have e (u v w : ℂ) : dotR (u-v) w = dotR u w - dotR v w := by
    simp only [dotR,sub_mul,Complex.sub_re]
  have g : PulseOverlap.longitudinal j i 0 = 0 := by
    simp [PulseOverlap.longitudinal,PulseOverlap.atZero]
  unfold PulseOverlap.seen PulseOverlap.along
  rw [PulseOverlap.field j i h.ge environment.self_of_nhds.1,g,add_zero,
      PulseRecord.matchSpring j i h.ge,PulseOverlap.shape j i h,e,PulseWake.scale,PulseWake.scale]
  constructor <;> linarith only [(abs_le.mp d).1,(abs_le.mp d).2,a.1,
    mul_le_mul_of_nonpos_right PulseRegulation.factorBounds.1 a.1,
    mul_le_mul_of_nonpos_right PulseRegulation.factorBounds.2 a.1]

theorem projectedSum (j : CubicSite) (hj : 0 < lateral j) :
    (1737/130321)*incident j (signal j) ≤ PulseOverlap.received j (signal j) ∧
    PulseOverlap.received j (signal j) ≤ (618/130321)*incident j (signal j) := by
  unfold incident PulseOverlap.received PulseSlice.layer
  rw [Finset.mul_sum,Finset.mul_sum]
  constructor <;> apply Finset.sum_le_sum <;> intro i _ <;> split
  · next h =>
    have a := (projection j i hj h).1
    unfold PulseOverlap.along PulseOverlap.seen at a
    linarith only [a]
  · simp
  · next h =>
    have a := (projection j i hj h).2
    unfold PulseOverlap.along PulseOverlap.seen at a
    linarith only [a]
  · simp

theorem signedBase (j : CubicSite) (hj : 0 < lateral j) (far : depth j+6 < 0) :
    PulseOverlap.balance j 9 < 0.009 * old j := by
  have n := PulseSlice.firstNeg j hj
  obtain ⟨l,u⟩ := PulseSlice.rangeBound j hj far
  rw [le_div_iff_of_neg n] at l
  rw [div_le_iff_of_neg n] at u
  have f := sub_nonneg.mpr PulseRegulation.factorBounds.1
  have r := mul_le_mul_of_nonneg_left u f
  have p := mul_le_mul_of_nonpos_right PulseRegulation.factorBounds.2 n.le
  unfold PulseOverlap.balance PulseOverlap.nearPart PulseOverlap.farPart
    PulseRegulation.nearPart PulseRegulation.farPart PulseOverlap.sourceIn PulseOverlap.sourceOut
  linarith only [n,l,p,r,(PulseRegulation.layerBounds j hj far).2,
    (projectedSum j hj).1,(PulseOverlap.strict j hj far).2.1]

/-- Net contribution left at the near plane after subtracting nine copies of
    the far plane. The middle band cancels exactly, regardless of its sign. -/
def residualNine (j : CubicSite) :=
  PulseRegulation.bondsLayer j - 5/4 * incident j (PulseOverlap.residual j) +
    90 * PulseOverlap.received j (PulseOverlap.residual j)

def adjustment (j : CubicSite) :=
  residualNine j - (forwardRatio j-9) * PulseRecord.upperGap j

theorem combined (j : CubicSite) (far : depth j+6 < 0) :
    PulseInteractions.test j = PulseOverlap.balance j 9 + adjustment j := by
  obtain ⟨a,b⟩ := PulseOverlap.records j far
  rw [← PulseInteractions.six j far,PulseRecord.lastChange,← add_sub_assoc,a,b]
  unfold PulseOverlap.balance adjustment residualNine
  rw [b]
  unfold PulseOverlap.nearRest PulseOverlap.farRest PulseSlice.forwardRatio
  ring

theorem combinedUpper (j : CubicSite) (hj : 0 < lateral j) (far : depth j+6 < 0) :
    PulseInteractions.test j < adjustment j - 0.009 * (-old j) := by
  rw [combined j far]
  linarith only [signedBase j hj far]

theorem mustOvercome (j : CubicSite) (hj : 0 < lateral j) (far : depth j+6 < 0) (ω : ℝ)
    (turn : Joint.slopeAt (PulseTail.tandemShot j 3) ω (PulseRecord.span j) < 0) :
    0 < 0.009 * (-old j) ∧ 0.009 * (-old j) < adjustment j := by
  have a := (PulseInteractions.inward j far ω).mp turn
  exact ⟨mul_pos (by norm_num) (neg_pos.mpr (PulseSlice.firstNeg j hj)),
    by linarith only [a,combinedUpper j hj far]⟩

def difference (j i : CubicSite) :=
  (90:ℂ) * launchField j 0 4 i - ((5/4:ℝ):ℂ)*z j i

theorem cancellation (j i : CubicSite) (h : depth i = depth j+5) :
    ‖difference j i‖ ≤ 0.506 * ‖z j i‖ := by
  have g : PulseOverlap.longitudinal j i 0 = 0 := by
    simp [PulseOverlap.longitudinal,PulseOverlap.atZero]
  let t : ℝ := 90*PulseSlice.factor*(3/361) - 5/4
  have a : difference j i = (t:ℂ)*z j i - (90:ℂ)*transverse j i 0 := by
    rw [difference,PulseOverlap.field j i h.ge environment.self_of_nhds.1,g,add_zero,
      PulseRecord.matchSpring j i h.ge,PulseOverlap.shape j i h]
    unfold t
    push_cast
    ring
  have b : |t| ≤ 0.376 := by
    unfold t
    have q : 62 ≤ Stage2.bath := by norm_num [Stage2.bath,Stage2.slope,Stage2.w]
    have l : 1 + 62/361 ≤ PulseSlice.factor := by unfold PulseSlice.factor; linarith only [q]
    rw [abs_le]
    constructor <;> linarith only [l,PulseRegulation.factorBounds.2]
  rw [a]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    show ‖(90:ℂ)‖ = (90:ℝ) by norm_num]
  linarith only [mul_le_mul_of_nonneg_right b (norm_nonneg (z j i)),
    deviation j i h,norm_nonneg (z j i)]

open LightDeflection.PulseInteractions (fifth tBound cost cost3)

def errorBound (j : CubicSite) :=
  cost j 3 (cost3 j) + cost j 5 (fun i => 0.506 * ‖z j i‖ * tBound j i)

theorem residualBound (j : CubicSite) : |residualNine j| ≤ errorBound j := by
  have a : -5/4 * incident j (PulseOverlap.residual j) +
      90 * PulseOverlap.received j (PulseOverlap.residual j) =
      PulseInteractions.read j 5 (fun i => dotR (difference j i) (fifth j i)) := by
    unfold incident PulseOverlap.received PulseInteractions.read PulseSlice.layer
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split
    · next h =>
      have e (u v w : ℂ) : dotR (u-v) w = dotR u w - dotR v w := by
        simp [dotR,sub_mul]
      dsimp only
      rw [PulseInteractions.fifthLaw j i h,difference,e,
        show (90:ℂ) = ((90:ℝ):ℂ) by norm_num,PulseWake.scale,PulseWake.scale]
      ring
    · ring
  rw [residualNine,(PulseInteractions.three j).1,sub_eq_add_neg,add_assoc,
    ← neg_mul,← neg_div, a,errorBound]
  apply (abs_add_le _ _).trans
  apply add_le_add (PulseInteractions.estimate j 3 _ _ (fun i _ =>
    (PulseInteractions.initialBounds j i).1))
  apply PulseInteractions.estimate
  intro i h
  have q := cancellation j i h
  exact (PulseInteractions.absolute _ _).trans
    (mul_le_mul q (PulseInteractions.transverseBound j i h) (norm_nonneg _) ((norm_nonneg _).trans q))

/-- Threshold for the *original* far numerator. No lateral sign is assumed. -/
def threshold (j : CubicSite) :=
  (PulseOverlap.balance j 9 + residualNine j) / (forwardRatio j - 9)

theorem signRule (j : CubicSite) (far : depth j+6 < 0) :
    (0 < PulseInteractions.test j ↔ PulseRecord.upperGap j < threshold j) ∧
    (PulseInteractions.test j = 0 ↔ PulseRecord.upperGap j = threshold j) ∧
    (PulseInteractions.test j < 0 ↔ threshold j < PulseRecord.upperGap j) := by
  have p := sub_pos.mpr (ratio j)
  rw [combined j far,threshold,lt_div_iff₀ p,eq_div_iff p.ne',div_lt_iff₀ p,adjustment]
  refine ⟨?_,?_,?_⟩ <;> constructor <;> intro a <;> linarith only [a]

theorem interval (j : CubicSite) (far : depth j+6 < 0) :
    PulseOverlap.balance j 9 - (forwardRatio j - 9) * PulseRecord.upperGap j - errorBound j
      ≤ PulseInteractions.test j ∧
    PulseInteractions.test j ≤ PulseOverlap.balance j 9 -
      (forwardRatio j - 9) * PulseRecord.upperGap j + errorBound j := by
  rw [combined j far,adjustment]
  obtain ⟨a,b⟩ := abs_le.mp (residualBound j)
  constructor <;> linarith only [a,b]

theorem inwardCriterion (j : CubicSite) (far : depth j+6 < 0) (ω : ℝ) :
    Joint.slopeAt (PulseTail.tandemShot j 3) ω (PulseRecord.span j) < 0 ↔
      PulseRecord.upperGap j < threshold j := by
  rw [PulseInteractions.inward j far,(signRule j far).1]

theorem outwardCriterion (j : CubicSite) (hj : 0 < lateral j) (far : depth j+6 < 0)
    (h : errorBound j ≤ 0.009 * (-old j) + (forwardRatio j-9) * PulseRecord.upperGap j) :
    PulseInteractions.test j < 0 := by
  linarith only [h,(interval j far).2,signedBase j hj far]

/-- A centered launch has no mirror-odd field, even at nonzero source strength. -/
theorem onAxis (j : CubicSite) (h : lateral j = 0) (n : ℕ) (i : CubicSite) :
    PulseWake.odd j n i = 0 := by
  have v : PulseSlice.variation j n i = fun _ => 0 := by
    funext s
    have x : lit (setup j) s n = viewed (lateral j) (lit (setup j) s n) := by
      have q := packetMirror (setup j).a (setup j).e (setup j).A (setup j).c
        (b:=lateral j) (s:=s) (Or.inl h) n
      rw [show reflected (lateral j) (setup j).A = (setup j).A from tandemSymmetry j] at q
      exact q
    have y : launchField j s n i = launchField j s n (mirror (lateral j) i) :=
      congrArg (fun q : Q => q.chi i 0) x
    simp [PulseSlice.variation,PulseSlice.skewPart,y]
  have d := PulseSlice.response j i n
  rw [v] at d
  exact d.unique (hasDerivAt_const _ _)

/-- Symmetry check on all six pairs, without an assumed sign of a detector. -/
theorem centeredSum (j : CubicSite) (far : depth j+6 < 0) (h : lateral j = 0) :
    PulseInteractions.test j = 0 := by
  have k : PulseRecord.known j = inside j + old j := rfl
  rw [← PulseInteractions.six j far,k,PulseRecord.lastChange,
    PulseSlice.lower,PulseSlice.upper,PulseSlice.interior,PulseSlice.oldLayer]
  simp [PulseSlice.band,PulseSlice.layer,PulseSlice.contrast,PulseSlice.mix,
    PulseWake.moment,Flyby.plane,PulseSlice.mixBond,onAxis j h,dotR]

end LightDeflection.PulseRatio
