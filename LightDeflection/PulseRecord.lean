import LightDeflection.PulsePhase
noncomputable section
namespace LightDeflection.PulseRecord
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.Joint
open LightDeflection.PulseTail (tandemShot)
open LightDeflection.PulseFront (screen reading tip power)
set_option maxHeartbeats 900000

/-- The new reading uses a larger screen. The old flux is zero on the added sites. -/
theorem extend (j : CubicSite) (n : ℕ) (s : ℝ) (t : ℤ) (w : Flyby.Bond) :
    reading j (n+1) s t w = reading j n s t w +
      Flyby.plane (screen j (n+1)) t w (Carrier.flow (lit (setup j) s) n) := by
  have more : screen j n ⊆ screen j (n+1) := reachMono _ (by omega)
  have a : reading j n s t w =
      Flyby.plane (screen j (n+1)) t w (Carrier.across (setup j) s n) := by
    change Flyby.plane (screen j n) _ _ _ = _
    unfold Flyby.plane
    apply Finset.sum_subset more
    intro i _ off
    have z (d : C19Neighbor) : Carrier.across (setup j) s n i d = 0 :=
      Finset.sum_eq_zero fun _ h => Carrier.offFlow (setup j) s (N:=n) off (Finset.mem_range.mp h) d
    simp [z]
  rw [a]
  change Flyby.plane (screen j (n+1)) _ _ _ = _
  unfold Flyby.plane
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  simp only [Carrier.across,Finset.sum_range_succ,mul_add]
  split <;> simp

def increment (b c w : ℂ) := dotR b w / 2 + (Complex.normSq c - Complex.normSq w)/4

theorem firstFlow (j i : CubicSite) {m : ℕ} (hm : 0 < m) (s : ℝ)
    (h : tip j m < depth i) (d : C19Neighbor) :
    Carrier.flow (lit (setup j) s) m i d =
      c19Weight d * increment (launchField j s (m+1) (nb i d))
        (launchField j s (m+2) (nb i d)) (launchField j s (m+2) i) := by
  have a := PulseFront.outside j i m s (by have := abs_nonneg (lateral i-lateral j); omega) m le_rfl
  have b : launchField j s m (nb i d) = 0 := by
    cases m with
    | zero => omega
    | succ k =>
      exact (PulseFront.outside j _ k s (by
        have := abs_nonneg (lateral (nb i d) - lateral j)
        have hd := (Dynamic.bounds d).1
        unfold tip at *
        rw [stepDepth]; omega) k le_rfl).2
  change c19Weight d * Carrier.flux (launchField j s m i) (launchField j s (m+1) i)
    (launchField j s (m+2) i) (launchField j s m (nb i d))
    (launchField j s (m+1) (nb i d)) (launchField j s (m+2) (nb i d)) = _
  simp [a.1,a.2,b,Carrier.flux,increment,dotR]

def spring (j i : CubicSite) (m : ℕ) (s : ℝ) :=
  Dynamic.gain * ∑ d, (c19Weight d:ℂ) * launchField j s (m+1) (nb i d)

theorem matchSpring (j i : CubicSite) (h : depth j + 5 ≤ depth i) :
    spring j i 2 0 = Dynamic.gain * ((PulseWake.totalShape j i:ℂ) * launchGain j) := by
  unfold spring PulseWake.totalShape
  rw [Complex.ofReal_sum,Finset.sum_mul]
  apply congrArg (Dynamic.gain * ·)
  apply Finset.sum_congr rfl
  intro e _
  rw [PulseWake.aligned (PulseWake.deepNeighbor h e),Complex.ofReal_mul,mul_assoc]

def entering (i : CubicSite) (t : ℤ) := Finset.univ.filter (fun d : C19Neighbor => depth (nb i d) < t)

def weight (i : CubicSite) (t : ℤ) := ∑ d ∈ entering i t, c19Weight d

theorem weightCap (i : CubicSite) (t : ℤ) : weight i t ≤ 24 := by
  rw [← Carrier.total]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun d _ _ => (wPos d).le)

theorem incoming (j i : CubicSite) (m : ℕ) (s : ℝ) (t : ℤ) (h : tip j m < t)
    (w : ℂ) :
    (∑ d ∈ entering i t, c19Weight d * dotR (launchField j s (m+1) (nb i d)) w) =
      (361/2) * dotR (spring j i m s) w := by
  have a : (∑ d ∈ entering i t, c19Weight d * dotR (launchField j s (m+1) (nb i d)) w) =
      ∑ d, c19Weight d * dotR (launchField j s (m+1) (nb i d)) w := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro d _ hd
    simp [entering] at hd
    have z := (PulseFront.outside j (nb i d) m s
      (by have := abs_nonneg (lateral (nb i d)-lateral j); omega) m le_rfl).2
    simp [z,dotR]
  rw [a,spring,Receiver.gainTurn,← mul_assoc,show (361/2:ℝ)*(2/361)=1 by norm_num,one_mul]
  simp only [dotR,Finset.sum_mul,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro d _
  exact (PulseWake.scale _ _ _).symm

def stored (j i : CubicSite) (m : ℕ) (s : ℝ) (t : ℤ) :=
  ∑ d ∈ entering i t, c19Weight d * power j (m+1) s (nb i d)

/-- Exact next transfer, including the two final powers and the mixed term. -/
theorem row (j i : CubicSite) {m : ℕ} (hm : 0 < m) (s : ℝ) (t : ℤ)
    (h : tip j m < t) (hi : t ≤ depth i) :
    let w := launchField j s (m+2) i
    4 * (∑ d ∈ entering i t, Carrier.flow (lit (setup j) s) m i d) =
      stored j i m s t + 361 * dotR (spring j i m s) w - weight i t * Complex.normSq w := by
  intro w
  have b := incoming j i m s t h w
  rw [show (361:ℝ) * dotR (spring j i m s) w =
      2 * ∑ d ∈ entering i t, c19Weight d * dotR (launchField j s (m+1) (nb i d)) w
        by rw [b]; ring]
  rw [stored,weight,Finset.sum_mul,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  rw [firstFlow j i hm s (lt_of_lt_of_le h hi) d,increment,power]
  unfold w
  ring

theorem returned (v w : ℂ) (h : ‖v-w‖ ≤ ‖v‖) :
    Complex.normSq w ≤ 2 * dotR v w := by
  have p := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,Complex.normSq_sub] at p
  change Complex.normSq v + Complex.normSq w - 2 * dotR v w ≤ Complex.normSq v at p
  linarith

theorem absorption (j i : CubicSite) (h : depth j + 5 ≤ depth i) :
    ‖spring j i 2 0 - launchField j 0 4 i‖ ≤ ‖spring j i 2 0‖ := by
  rw [matchSpring j i h,PulseWake.splitForce j i h,sub_sub_cancel]
  exact (PulseWake.areaCap h).trans (mul_le_of_le_one_left (norm_nonneg _) (by norm_num))

theorem lower (j i : CubicSite) {m : ℕ} (hm : 0 < m) (s : ℝ) (t : ℤ)
    (h : tip j m < t) (hi : t ≤ depth i)
    (cap : ‖spring j i m s - launchField j s (m+2) i‖ ≤ ‖spring j i m s‖) :
    stored j i m s t / 4 + (313/8) * power j (m+1) s i ≤
      ∑ d ∈ entering i t, Carrier.flow (lit (setup j) s) m i d := by
  have e := row j i hm s t h hi
  dsimp only at e
  rw [power]
  linarith only [e,returned _ _ cap,
    mul_le_mul_of_nonneg_right (weightCap i t) (Complex.normSq_nonneg (launchField j s (m+2) i))]

theorem storedPos (j i : CubicSite) (m : ℕ) (s : ℝ) (t : ℤ) : 0 ≤ stored j i m s t :=
  Finset.sum_nonneg fun d _ => mul_nonneg (wPos d).le (Complex.normSq_nonneg _)

theorem planePos (D : Finset CubicSite) (t : ℤ) (f : Flyby.Bond)
    (pos : ∀ i, t ≤ depth i → 0 ≤ ∑ d ∈ entering i t, f i d)
    (l : CubicSite) (mem : l ∈ D) (e : t ≤ depth l)
    (p : 0 < ∑ d ∈ entering l t, f l d) :
    0 < Flyby.plane D t mass f := by
  have convertRow (i : CubicSite) :
      (∑ d, if t ≤ depth i ∧ depth (nb i d) < t then mass i d * f i d else 0) =
      if t ≤ depth i then ∑ d ∈ entering i t, f i d else 0 := by
    by_cases hh : t ≤ depth i <;> simp [hh,mass,entering,Finset.sum_filter]
  unfold Flyby.plane
  simp_rw [convertRow]
  apply Finset.sum_pos'
  · intro i _
    split
    · exact pos i (by assumption)
    · exact le_rfl
  exact ⟨l,mem,by rw [ite_eq_left e]; exact p⟩

theorem witness (j : CubicSite) (m : ℕ) :
    ∃ l ∈ screen j m, depth l = tip j m ∧ 0 < power j m 0 l := by
  let l := (PulseFront.detector j).station m
  have p : 0 < power j m 0 l := Receiver.frontNonzero (PulseFront.detector j) m
  have mem : l ∈ reach (tandem j) m := by
    by_contra off
    have z : launchField j 0 (m+1) l = 0 :=
      (Carrier.silent (setup j) 0 (N:=m) off m le_rfl).2
    simp [power,z] at p
  exact ⟨l,reachMono (tandem j) (Nat.le_succ _) mem,(PulseFront.detector j).rangeLaw m,p⟩

theorem increase (j : CubicSite) (m : ℕ) (hm : 0 < m) (t : ℤ) (lo : tip j m < t)
    (hi : t ≤ tip j m + 2)
    (cap : ∀ i, t ≤ depth i →
      ‖spring j i m 0 - launchField j 0 (m+2) i‖ ≤ ‖spring j i m 0‖) :
    reading j m 0 t mass < reading j (m+1) 0 t mass := by
  have nonneg (i : CubicSite) (e : t ≤ depth i) :
      0 ≤ ∑ d ∈ entering i t, Carrier.flow (lit (setup j) 0) m i d := by
    apply le_trans _ (lower j i hm 0 t lo e (cap i e))
    have u : 0 ≤ power j (m+1) 0 i := Complex.normSq_nonneg _
    exact add_nonneg (div_nonneg (storedPos j i m 0 t) (by norm_num))
        (mul_nonneg (by norm_num) u)
  obtain ⟨l,mem,dl,p⟩ := witness j (m+1)
  have e : t ≤ depth l := by rw [dl]; unfold tip at *; omega
  have pos : 0 < ∑ d ∈ entering l t, Carrier.flow (lit (setup j) 0) m l d := by
    apply lt_of_lt_of_le _ (lower j l hm 0 t lo e (cap l e))
    exact add_pos_of_nonneg_of_pos (div_nonneg (storedPos j l m 0 t) (by norm_num))
      (mul_pos (by norm_num) p)
  exact (lt_add_of_pos_right _ (planePos (screen j (m+1)) t _ nonneg l mem e pos)).trans_eq
    (extend j m 0 t mass).symm

theorem full (j : CubicSite) (t : ℤ) (lo : depth j + 5 ≤ t) (hi : t ≤ depth j + 6) :
    0 < reading j 2 0 t mass ∧ reading j 2 0 t mass < reading j 3 0 t mass := by
  have a : tip j (1+1) < t := by norm_num [tip]; omega
  have b : t ≤ tip j (1+1)+2 := by norm_num [tip]; omega
  exact ⟨PulseFront.forward j 1 t a b,increase j 2 (by decide) t a b (fun i e => absorption j i (lo.trans e))⟩

def span (j : CubicSite) : Joint.Span (tandemShot j 3) where
  lo := depth j + 5
  hi := depth j + 6
  ordered := by omega
  enter := (full j _ le_rfl (by omega)).1.trans (full j _ le_rfl (by omega)).2
  leave := (full j _ (by omega) le_rfl).1.trans (full j _ (by omega) le_rfl).2

theorem weakForward (j : CubicSite) (t : ℤ) (lo : depth j+5 ≤ t) (hi : t ≤ depth j+6) :
    ∀ᶠ s : ℝ in 𝓝 0, 0 < reading j 2 s t mass ∧ reading j 2 s t mass < reading j 3 s t mass := by
  have a := full j t lo hi
  have u := (Carrier.smoothNet (setup j) 2 t mass).continuousAt
  have v := (Carrier.smoothNet (setup j) 3 t mass).continuousAt
  exact (u.eventually (lt_mem_nhds a.1)).and (u.eventually_lt v a.2)

theorem earlySegment (j : CubicSite) (hj : 0 < lateral j) (far : depth j+6 < 0) :
    0 < PulseTail.segment (span j) 3 := by
  obtain ⟨a,b⟩ := PulsePhase.pair j hj far (by decide : 2 < 3) (span j).enter
  change 0 < (PulseTail.plane (tandemShot j 3) 3 (depth j+6) -
    PulseTail.plane (tandemShot j 3) 3 (depth j+5)) / Flyby.separation (depth j+5) (depth j+6)
  rw [b,zero_sub]
  exact div_pos (neg_pos.mpr a) (sub_pos.mpr (by exact_mod_cast (show depth j+5 < depth j+6 by omega)))

/-- If the previous wave is present at a crossing into the maximal plane,
both ends of that crossing are on axis. -/
theorem onAxis (j i : CubicSite) (m : ℕ) (s : ℝ)
    (h : tip j m + 2 ≤ depth i) (d : C19Neighbor)
    (live : launchField j s (m+1) (nb i d) ≠ 0) :
    Flyby.offset (lateral j) i d = 0 := by
  have r : |lateral (nb i d)-lateral j| + depth (nb i d) ≤ tip j m :=
    le_of_not_gt (fun g => live ((PulseFront.outside j _ m s g m le_rfl).2))
  have a := abs_nonneg (lateral (nb i d) - lateral j)
  have b := (Dynamic.bounds d).1
  rw [stepDepth] at r
  have e : d = 14 := by
    by_contra ne
    have := (Dynamic.bounds d).2.2 ne
    omega
  have g : lateral (nb i d) = lateral j :=
    sub_eq_zero.mp (abs_nonpos_iff.mp (by omega))
  have f : lateral i = lateral j := by
    rwa [lateralStep,e,show skew 14 = 0 by rfl,add_zero] at g
  simp [Flyby.offset,arm,g,f]

theorem centered (j i : CubicSite) (m : ℕ) (s : ℝ)
    (h : tip j m ≤ depth i) :
    power j m s (mirror (lateral j) i) = power j m s i := by
  by_cases a : lateral i = lateral j
  · rw [fixedMirror a]
  have b : lateral (mirror (lateral j) i) ≠ lateral j := by simp [lateral,mirror] at a ⊢; omega
  have z (l : CubicSite) (u : lateral l ≠ lateral j) (q : tip j m ≤ depth l) :
      power j m s l = 0 := by
    have d := abs_pos.mpr (sub_ne_zero.mpr u)
    simp [power,(PulseFront.outside j l m s (by omega) m le_rfl).2]
  rw [z i a h,z _ b (by rwa [sameDepth])]

theorem neutral (j : CubicSite) (m : ℕ) (s : ℝ) (t : ℤ) (h : tip j m ≤ t) :
    Flyby.plane (screen j m) t (Flyby.offset (lateral j))
      (fun i d => c19Weight d * (power j m s i / 4)) = 0 := by
  let F := Flyby.plane (screen j m) t (Flyby.offset (lateral j))
      (fun i d => c19Weight d * (power j m s i / 4))
  suffices F = -F by linarith only [this]
  have sym : Dynamic.reflected (lateral j) (screen j m) = screen j m :=
    OpticalReflection.screenSym (tandemShot j m)
  unfold F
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
  split
  · next c => rw [centered j i m s (h.trans c.1)]; ring
  · simp

theorem outerMoment (j : CubicSite) {m : ℕ} (hm : 0 < m) (s : ℝ) (t : ℤ)
    (ht : tip j m + 2 ≤ t) :
    reading j (m+1) s t (Flyby.offset (lateral j)) =
      PulseFront.lastPlane j (m+1) t (Flyby.offset (lateral j)) (power j (m+1) s) := by
  have a : tip j (m+1) ≤ t := by unfold tip at *; omega
  have b (i : CubicSite) (hi : t ≤ depth i) (d : C19Neighbor) :
      Carrier.across (setup j) s (m+1) i d =
      c19Weight d * (power j m s (nb i d) / 4) + Carrier.flow (lit (setup j) s) m i d := by
    rw [Carrier.across,Finset.sum_range_succ]
    congr 1
    cases m with
    | zero => omega
    | succ k => exact PulseFront.boundaryOnly j i k s (by omega) d
  change Flyby.plane (screen j (m+1)) _ _ _ = _
  rw [← sub_zero (PulseFront.lastPlane _ _ _ _ _),← neutral j (m+1) s t a]
  unfold PulseFront.lastPlane Flyby.plane
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  split
  · next z =>
    rw [b i z.1 d,firstFlow j i hm s (by omega) d]
    by_cases live : launchField j s (m+1) (nb i d) = 0
    · simp only [power,increment,live,map_zero,dotR,zero_mul,Complex.zero_re]
      ring
    · rw [onAxis j i m s (by omega) d live]
      ring
  · simp

theorem outerSlope (j : CubicSite) {m : ℕ} (hm : 0 < m) (t : ℤ)
    (ht : tip j m + 2 ≤ t) :
    HasDerivAt (fun s => reading j (m+1) s t (Flyby.offset (lateral j)))
      (PulseFront.lastPlane j (m+1) t (Flyby.offset (lateral j)) (PulseFront.gap j (m+1)) / 2) 0 := by
  have e : (fun s => reading j (m+1) s t (Flyby.offset (lateral j))) = fun s =>
      PulseFront.lastPlane j (m+1) t (Flyby.offset (lateral j))
        (fun i => power j (m+1) s i - power j (m+1) s (mirror (lateral j) i)) / 2 := by
    funext s
    rw [PulseFront.paired,outerMoment j hm s t ht]
  rw [e]
  apply HasDerivAt.div_const
  unfold PulseFront.lastPlane Flyby.plane
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro d _
  by_cases k : t ≤ depth i ∧ depth (nb i d) < t
  · simp only [k]
    exact (((PulseFront.gapRate j (m+1) (nb i d)).div_const 4).const_mul _).const_mul _
  · simp only [k,ite_false]; exact hasDerivAt_const _ _

open LightDeflection.Accumulated
open LightDeflection.PulseWake (odd)

theorem finish (x : Shot) (i l : CubicSite) :
    action (PulseTail.control x) (PulseTail.force x) x.N i l =
      PulseTail.kept x x.N i l +
        (dotR (PulseTail.control x (x.N+1) l - PulseTail.control x x.N i) (PulseTail.delta x x.N i) +
         dotR (PulseTail.control x x.N l - PulseTail.control x (x.N+1) i) (PulseTail.delta x (x.N+1) i)) := by
  change (∑ k ∈ Finset.range x.N, dotR
    (Accumulated.weight (Accumulated.trace (PulseTail.control x) i)
      (Accumulated.trace (PulseTail.control x) l) x.N k)
    (Accumulated.trace (PulseTail.force x) i k)) = _
  rw [PulseTail.collapse]
  apply congrArg (· + _)
  unfold PulseTail.kept PulseTail.early
  apply Finset.sum_congr rfl
  intro k hk
  rw [ite_eq_left (Finset.mem_range.mp hk)]

def current (j : CubicSite) (m : ℕ) : Flyby.Bond := fun i d =>
  let l := nb i d
  c19Weight d * (dotR (launchField j 0 (m+1) l - launchField j 0 (m+2) i) (odd j (m+2) i) +
    dotR (launchField j 0 (m+2) l) (odd j (m+2) l))

def previous (j : CubicSite) (m : ℕ) : Flyby.Bond := fun i d =>
  c19Weight d * (PulseFront.gap j m (nb i d)/4)

theorem allTerms (j i : CubicSite) (m : ℕ) (h : tip j m < depth i) (d : C19Neighbor) :
    let x := tandemShot j (m+1)
    2 * Accumulated.accumulated (PulseTail.control x) (PulseTail.force x) x.N i d =
      PulseTail.partialBond x (m+1) i d + previous j m i d + current j m i d := by
  intro x
  have r := PulseWake.relay j (Nat.lt_succ_self m) i h d
  have eq : PulseFront.gap j m (nb i d) =
      4 * dotR (launchField j 0 (m+1) (nb i d)) (odd j (m+1) (nb i d)) := rfl
  have p : PulseTail.control x (m+1) i = 0 :=
    (PulseFront.outside j i m 0 (by have := abs_nonneg (lateral i-lateral j); omega) m le_rfl).2
  have z : PulseTail.delta x (m+1) i = 0 := PulseWake.dark j i m m le_rfl h
  rw [Accumulated.accumulated,finish,finish]
  have nx : x.N = m+1 := rfl
  rw [nx,p,z,previous,eq,current]
  change 2 * (c19Weight d * ((PulseTail.kept x (m+1) i (nb i d) +
    (dotR (launchField j 0 (m+2) (nb i d)-0) 0 +
      dotR (launchField j 0 (m+1) (nb i d) - launchField j 0 (m+2) i) (odd j (m+2) i)) -
    (PulseTail.kept x (m+1) (nb i d) i +
      (dotR (launchField j 0 (m+2) i - launchField j 0 (m+1) (nb i d)) (odd j (m+1) (nb i d)) +
       dotR (0-launchField j 0 (m+2) (nb i d)) (odd j (m+2) (nb i d))))) / 2)) = _
  change PulseTail.partialBond x (m+1) i d = _ at r
  rw [PulseTail.partialBond] at r ⊢
  simp only [dotR,sub_mul,Complex.sub_re,star_zero,mul_zero,Complex.zero_re,zero_mul] at r ⊢
  linarith only [r]

theorem raw (j : CubicSite) (m : ℕ) (t : ℤ) (h : tip j m < t) :
    let x := tandemShot j (m+1)
    let sum := Flyby.plane (screen j (m+1)) t (Flyby.offset (lateral j))
    2 * sum (Accumulated.accumulated (PulseTail.control x) (PulseTail.force x) x.N) =
      sum (PulseTail.partialBond x (m+1)) + sum (previous j m) + sum (current j m) := by
  dsimp only
  unfold Flyby.plane
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  split
  · next e =>
    rw [mul_left_comm,allTerms j i m (lt_of_lt_of_le h e.1) d,mul_add,mul_add]
  · simp

theorem oldSign (j : CubicSite) (hj : 0 < lateral j) :
    PulseWake.moment j 3 (previous j 2) ≤
      PulseFront.lastPlane j 2 (depth j+5) (Flyby.offset (lateral j)) (PulseFront.gap j 2) := by
  have more : screen j 2 ⊆ screen j 3 := reachMono _ (by decide : 2+1 ≤ 3+1)
  unfold PulseWake.moment PulseFront.lastPlane Flyby.plane previous
  apply Finset.sum_le_sum_of_subset_of_nonpos more
  intro i _ _
  apply Finset.sum_nonpos
  intro d _
  split
  · next e => exact PulseFront.eachCrossing j i hj d e
  · exact le_rfl

def known (j : CubicSite) :=
  PulseWake.moment j 3 (PulseTail.partialBond (tandemShot j 3) 3) +
    PulseWake.moment j 3 (previous j 2)

theorem credit (j : CubicSite) (hj : 0 < lateral j) (far : depth j + 6 < 0) :
    known j ≤ (1 + (89/361)*(2/361)) *
      PulseFront.lastPlane j 2 (depth j+5) (Flyby.offset (lateral j)) (PulseFront.gap j 2) := by
  have a := PulsePhase.margin j hj far (by decide : 2 < 3)
  have b := PulseWake.allSprings j hj 3
  have c := PulseWake.initialMargin j hj (by decide : 2 ≤ 3)
  unfold known
  linarith only [a,b,c,oldSign j hj]

theorem knownNeg (j : CubicSite) (hj : 0 < lateral j) (far : depth j + 6 < 0) :
    known j < 0 :=
  (credit j hj far).trans_lt (mul_neg_of_pos_of_neg (by norm_num) (PulseFront.strictPlane j hj))

theorem near (j : CubicSite) (ω : ℝ) :
    Joint.planeRate (tandemShot j 3) ω (depth j+5) =
      (known j + PulseWake.moment j 3 (current j 2)) / 2 / reading j 3 0 (depth j+5) mass := by
  rw [Accumulated.measure,Accumulated.atPlane,PulseTail.shared]
  have e := raw j 2 (depth j+5) (by norm_num [tip])
  have p : known j + PulseWake.moment j 3 (current j 2) =
      2 * PulseWake.moment j 3 (Accumulated.accumulated (PulseTail.control (tandemShot j 3))
        (PulseTail.force (tandemShot j 3)) 3) := e.symm
  rw [p,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rfl

def upperGap (j : CubicSite) :=
  PulseFront.lastPlane j 3 (depth j+6) (Flyby.offset (lateral j)) (PulseFront.gap j 3)

theorem farRate (j : CubicSite) (ω : ℝ) :
    Joint.planeRate (tandemShot j 3) ω (depth j+6) =
      upperGap j / 2 / reading j 3 0 (depth j+6) mass := by
  have h := outerSlope j (by decide : 0 < 2) (depth j+6) (by norm_num [tip]; omega)
  have eq : (fun s => Flyby.plane (reach (setup j).A (3+1)) (depth j+6) (Flyby.offset (lateral j))
      (linkRecord ω (lit (setup j) s) 3)) =
      (fun s => reading j 3 s (depth j+6) (Flyby.offset (lateral j))) :=
    funext fun s => (Joint.planeEq ω _ _ _ _ _).symm
  unfold Joint.planeRate
  simp only [tandemShot]
  rw [eq,h.deriv]
  rfl

/-- Comparison of the new layer on the two planes, with their own forward readings.
All weak field responses here are at the final layer 4. -/
def lastChange (j : CubicSite) :=
  PulseWake.moment j 3 (current j 2) -
    upperGap j * (reading j 3 0 (depth j+5) mass / reading j 3 0 (depth j+6) mass)

theorem complete (j : CubicSite) (ω : ℝ) :
    Joint.slopeAt (tandemShot j 3) ω (span j) =
      -(known j + lastChange j) /
        (2 * reading j 3 0 (depth j+5) mass * Flyby.separation (depth j+5) (depth j+6)) := by
  have a : 0 < reading j 3 0 (depth j+5) mass := (span j).enter
  have b : 0 < reading j 3 0 (depth j+6) mass := (span j).leave
  have c : 0 < Flyby.separation (depth j+5) (depth j+6) :=
    sub_pos.mpr (by exact_mod_cast (show depth j+5 < depth j+6 by omega))
  change (Joint.planeRate (tandemShot j 3) ω (depth j+6) -
    Joint.planeRate (tandemShot j 3) ω (depth j+5)) /
      Flyby.separation (depth j+5) (depth j+6) = _
  rw [farRate,near,lastChange]
  field_simp
  ring

theorem turnTest (j : CubicSite) (ω : ℝ) :
    Joint.slopeAt (tandemShot j 3) ω (span j) < 0 ↔ -known j < lastChange j := by
  have a : 0 < reading j 3 0 (depth j+5) mass := (span j).enter
  have c : 0 < Flyby.separation (depth j+5) (depth j+6) :=
    sub_pos.mpr (by exact_mod_cast (show depth j+5 < depth j+6 by omega))
  rw [complete,div_lt_iff₀ (by positivity),zero_mul]
  constructor <;> intro z <;> linarith only [z]

theorem required (j : CubicSite) (hj : 0 < lateral j) (far : depth j + 6 < 0)
    (ω : ℝ) (h : Joint.slopeAt (tandemShot j 3) ω (span j) < 0) :
    0 < -(1 + (89/361)*(2/361)) *
        PulseFront.lastPlane j 2 (depth j+5) (Flyby.offset (lateral j)) (PulseFront.gap j 2) ∧
    -(1 + (89/361)*(2/361)) *
        PulseFront.lastPlane j 2 (depth j+5) (Flyby.offset (lateral j)) (PulseFront.gap j 2) <
      lastChange j := by
  have a := (turnTest j ω).mp h
  exact ⟨mul_pos_of_neg_of_neg (by norm_num) (PulseFront.strictPlane j hj),
    by linarith only [credit j hj far,a]⟩

/-- On the outermost arrival plane the occupied control has one predecessor.
The known matter dominance along that chain bounds the area contribution. -/
theorem tipLoss (p : Receiver.Shot) (m : ℕ) :
    ‖Dynamic.gain * Receiver.leadC p m - Receiver.leadC p (m+1)‖ ≤
      ‖Dynamic.gain * Receiver.leadC p m‖ := by
  let b := (Stage2.history 0 (m+1)).psi (p.station (m+1)) 2
  let v := W (p.run (m+1)) (p.station m) 1
  let u := Receiver.leadC p m
  have bp : ‖b‖ ≤ 8 := Stability.bathCap _ _
  have h : Complex.normSq (b*u-v) ≤ 361*Complex.normSq u :=
    Receiver.inputCap p m (Receiver.dominates p m)
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at h
  have k : ‖b*u-v‖ ≤ 19 * ‖u‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [h]
  have r : ‖v‖ ≤ 27 * ‖u‖ := by
    have z := norm_sub_norm_le v (b*u)
    rw [norm_sub_rev,norm_mul] at z
    linarith only [z,k,mul_le_mul_of_nonneg_right bp (norm_nonneg u)]
  have step := (Receiver.stepTip p m).chi
  rw [Receiver.backStation] at step
  change ‖Dynamic.gain * u - (p.run (m+2)).chi (p.station (m+1)) 0‖ ≤ ‖Dynamic.gain * u‖
  rw [step]
  change ‖Dynamic.gain * u - Dynamic.gain * (u + star b*v/361)‖ ≤ _
  rw [mul_add,sub_add_cancel_left,norm_neg,norm_mul,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [norm_div,norm_mul,norm_star]
  norm_num
  linarith only [mul_le_mul bp r (norm_nonneg _) (by norm_num),norm_nonneg u]

theorem single (j : CubicSite) (m : ℕ) :
    spring j (nose j (m+1)) m 0 = Dynamic.gain * Receiver.leadC (PulseFront.detector j) m := by
  unfold spring
  rw [Finset.sum_eq_single (14:C19Neighbor)]
  · rw [show c19Weight 14 = 1 by norm_num [c19Weight,c19Coord],Complex.ofReal_one,one_mul]
    change Dynamic.gain * launchField j 0 (m+1) (back (nose j (m+1))) = _
    rw [Matter.tipBack]
    rfl
  · intro d _ hd
    have q : tip j m < depth (nb (nose j (m+1)) d) := by
      rw [stepDepth,atDepth]
      have := (Dynamic.bounds d).2.2 hd
      unfold tip; omega
    have z := (PulseFront.outside j _ m 0 (by
      have := abs_nonneg (lateral (nb (nose j (m+1)) d) - lateral j)
      exact q.trans_le (le_add_of_nonneg_left this)) m le_rfl).2
    rw [z,mul_zero]
  · simp

theorem outerCap (j : CubicSite) (m : ℕ) (i : CubicSite) (h : tip j m + 2 ≤ depth i) :
    ‖spring j i m 0 - launchField j 0 (m+2) i‖ ≤ ‖spring j i m 0‖ := by
  by_cases a : i ∈ reach (tandem j) (m+1)
  · have e := outermost j (m+1) a (by unfold tip at h; omega)
    rw [e,single]
    exact tipLoss (PulseFront.detector j) m
  · have z : launchField j 0 (m+2) i = 0 :=
      (Carrier.silent (setup j) 0 (N:=m+1) a (m+1) le_rfl).2
    rw [z,sub_zero]

theorem allDistances (j : CubicSite) (m : ℕ) (hm : 0 < m) :
    let t := tip j m + 2
    0 < reading j m 0 t mass ∧ reading j m 0 t mass < reading j (m+1) 0 t mass := by
  intro t
  have a : tip j m < t := by unfold t; omega
  refine ⟨?_,increase j m hm t a le_rfl (outerCap j m)⟩
  cases m with
  | zero => omega
  | succ n => exact PulseFront.forward j n _ a le_rfl

end LightDeflection.PulseRecord
