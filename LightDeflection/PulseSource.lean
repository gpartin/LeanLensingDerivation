import LightDeflection.PulseRatio
noncomputable section
namespace LightDeflection.PulseSource
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.PulseWake (control odd)
open LightDeflection.PulseInteractions (rates nextRate)
open LightDeflection.Joint
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 240000

/-- A scalar test direction in the initial regulator. The derivative of
    population also sees its discrete Laplacian, including at the origin. -/
abbrev Profile := CubicSite → ℝ
def point (l : CubicSite) : Profile := fun i => if l = i then 1 else 0
def densityInput (v : Profile) (i : CubicSite) :=
  2*χref*Stage2.slope*v i + 12 * radialLaplacian infiniteGeometry v i /χref
def turnInput (v : Profile) (i : CubicSite) :=
  -(Matter.H * (-2*χref*v i + densityInput v i)/2)
def rotorInput (v : Profile) (i : CubicSite) : ℂ :=
  ↑(turnInput v i) + ↑((-Matter.C * turnInput v i)/Matter.S)*Complex.I
def psiInput (v : Profile) (i : CubicSite) (n : ℕ) : ℂ :=
  (n * Matter.spin ^ (n-1) * rotorInput v i) * ↑(Real.sqrt bath) +
  Matter.spin ^ n * ↑(densityInput v i / (2*Real.sqrt bath))

def input (j : CubicSite) (n : ℕ) (v : Profile) : Q :=
  ⟨fun i k => if depth i ≤ depth j then 0 else if k = 2 then psiInput v i n else 0,
   fun i k => if depth i ≤ depth j then 0 else
     V2.clockAmplitude 1 (1/19) K n * (↑(-v i) * haloDirection k)⟩

def tangent (j : CubicSite) (v : Profile) : ℕ → Q
  | 0 => input j 0 v
  | 1 => input j 1 v
  | n+2 => nextRate (control j (n+1)) (tangent j v n) (tangent j v (n+1))

theorem physical (j : CubicSite) (n : ℕ) : tangent j c19SliceKernel n = rates j n := by
  have e (k) : input j k c19SliceKernel = PulseInteractions.seed j k := by
    have p (i) : psiInput c19SliceKernel i k = PulseInteractions.seedP i k := by
      simp only [psiInput,PulseInteractions.seedP,Matter.spinZero,Matter.popZero,
        rotorInput,PulseInteractions.dRotor,turnInput,PulseInteractions.dTurn,
        densityInput,c19_slice_kernel_fundamental,matterSlope,R1,P1]
    simp only [input,PulseInteractions.seed,p]
  induction n using Nat.twoStepInduction with
  | zero => exact e 0
  | one => exact e 1
  | more n a b => rw [tangent,rates,a,b]

def domain (j : CubicSite) := reach (tandem j) 9

/-- A linear expansion at the *same* control history. -/
def R (j : CubicSite) (f : Profile → ℝ) :=
  f c19SliceKernel = ∑ l ∈ domain j, c19SliceKernel l * f (point l)
def C (j : CubicSite) (f : Profile → ℂ) :=
  f c19SliceKernel = ∑ l ∈ domain j, (c19SliceKernel l:ℂ) * f (point l)
variable {j : CubicSite}

theorem R.add {f g} (a : R j f) (b : R j g) : R j (fun v => f v + g v) := by
  simp only [R,mul_add,Finset.sum_add_distrib];rw [a,b]
theorem R.sub {f g} (a : R j f) (b : R j g) : R j (fun v => f v - g v) := by
  simp only [R,mul_sub,Finset.sum_sub_distrib];rw [a,b]
theorem R.scale {f} (a : R j f) (x : ℝ) : R j (fun v => x * f v) := by
  simp only [R];rw [a,Finset.mul_sum];exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
theorem R.neg {f} (a : R j f) : R j (fun v => -f v) := by
  simp only [R,mul_neg,Finset.sum_neg_distrib];rw [a]
theorem R.div {f} (a : R j f) (x : ℝ) : R j (fun v => f v / x) := by
  simp only [R,← mul_div_assoc,← Finset.sum_div];rw [a]
theorem R.sum {ι : Type} (s : Finset ι) {f : ι → Profile → ℝ}
    (a : ∀ i ∈ s, R j (f i)) : R j (fun v => ∑ i ∈ s, f i v) := by
  simp only [R,Finset.mul_sum]
  rw [Finset.sum_comm (s:=domain j)]
  exact Finset.sum_congr rfl a
theorem R.zero (j) : R j (fun _ => 0) := by simp [R]
theorem R.cx {f} (a : R j f) : C j (fun v => ↑(f v)) := by
  simp only [C];rw [a,Complex.ofReal_sum];simp
theorem C.add {f g} (a : C j f) (b : C j g) : C j (fun v => f v + g v) := by
  simp only [C,mul_add,Finset.sum_add_distrib];rw [a,b]
theorem C.sub {f g} (a : C j f) (b : C j g) : C j (fun v => f v - g v) := by
  simp only [C,mul_sub,Finset.sum_sub_distrib];rw [a,b]
theorem C.scale {f} (a : C j f) (x : ℂ) : C j (fun v => x * f v) := by
  simp only [C];rw [a,Finset.mul_sum];exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
theorem C.right {f} (a : C j f) (x : ℂ) : C j (fun v => f v * x) := by
  simp only [C,← mul_assoc,← Finset.sum_mul];rw [a]
theorem C.neg {f} (a : C j f) : C j (fun v => -f v) := by
  simp only [C,mul_neg,Finset.sum_neg_distrib];rw [a]
theorem C.div {f} (a : C j f) (x : ℂ) : C j (fun v => f v / x) := by
  simp only [C,← mul_div_assoc,← Finset.sum_div];rw [a]
theorem C.conj {f} (a : C j f) : C j (fun v => star (f v)) := by
  simp only [C];rw [a,star_sum];simp
theorem C.dot {f} (a : C j f) (x : ℂ) : R j (fun v => dotR x (f v)) := by
  have h := a.conj.scale x
  simp only [C] at h
  simp only [R,dotR]
  rw [h,Complex.re_sum];simp
theorem C.sum {ι : Type} (s : Finset ι) {f : ι → Profile → ℂ}
    (a : ∀ i ∈ s, C j (f i)) : C j (fun v => ∑ i ∈ s, f i v) := by
  simp only [C,Finset.mul_sum]
  rw [Finset.sum_comm (s:=domain j)]
  exact Finset.sum_congr rfl a
theorem C.zero (j) : C j (fun _ => 0) := by simp [C]

theorem entry (i : CubicSite) (h : i ∈ domain j) : R j (fun v => v i) := by
  simp [R,point,mul_ite,h]
theorem neighbor {i : CubicSite} {m : ℕ} (h : i ∈ reach (tandem j) m) (d : C19Neighbor) :
    nb i d ∈ reach (tandem j) (m+1) := by
  apply Finset.mem_union_right
  exact Finset.mem_biUnion.mpr ⟨i,h,Finset.mem_image.mpr ⟨d,Finset.mem_univ _,rfl⟩⟩

theorem start {m : ℕ} (n : ℕ) {i : CubicSite} (h : i ∈ reach (tandem j) m) (hm : m ≤ 8) (k : Fin 3) :
    C j (fun v => (input j n v).chi i k) ∧ C j (fun v => (input j n v).psi i k) := by
  have a := entry i (j:=j) (reachMono _ (by omega : m ≤ 9) h)
  have b : R j (fun v => radialLaplacian infiniteGeometry v i) := by
    unfold radialLaplacian
    apply R.sum
    intro d _
    exact (a.sub (entry (nb i d) (reachMono _ (by omega : m+1 ≤ 9) (neighbor h d)))).scale _
  have p : R j (fun v => densityInput v i) := (a.scale _).add ((b.scale _).div _)
  have t : R j (fun v => turnInput v i) := ((((a.scale _).add p).scale _).div _).neg
  have r : C j (fun v => rotorInput v i) := t.cx.add (((t.scale _).div _).cx.right _)
  have s : C j (fun v => psiInput v i n) := ((r.scale _).right _).add ((p.div _).cx.scale _)
  by_cases e : depth i ≤ depth j
  · simp only [input,e,ite_true]; exact ⟨C.zero _,C.zero _⟩
  simp only [input,ite_eq_right e]
  refine ⟨(a.neg.cx.right _).scale _,?_⟩
  by_cases l : k = 2
  · simpa only [ite_eq_left l] using s
  · simp only [ite_eq_right l];exact C.zero _

open LightDeflection.PulseInteractions (rho dW springWell kickPsi kickChi)
def Local (j : CubicSite) (x : Profile → Q) (i : CubicSite) :=
  ∀ k, C j (fun v => (x v).chi i k) ∧ C j (fun v => (x v).psi i k)

theorem densitySum {f : Profile → C3} (h : ∀ k, C j (fun v => f v k)) (x : C3) :
    R j (fun v => rho x (f v)) :=
  R.sum Finset.univ (fun k _ => ((h k).dot (x k)).scale 2)

theorem exteriorSum {x : Profile → Q} {i} (h : Local j x i) (q : Q) (k) :
    C j (fun v => dW q (x v) i k) := by
  have t (r s : Fin 3) := ((((h r).1.right (q.psi i s)).sub
    ((h s).1.right (q.psi i r))).add
    (((h s).2.scale (q.chi i r)).sub ((h r).2.scale (q.chi i s))))
  fin_cases k
  · exact t 0 1
  · exact t 0 2
  · exact t 1 2

theorem adjFirst {f : Profile → C3} (h : ∀ k, C j (fun v => f v k)) (x : C3) (k) :
    C j (fun v => adj (f v) x k) := by
  fin_cases k
  · exact ((h 1).conj.neg.right (x 0)).sub ((h 2).conj.right (x 1))
  · exact ((h 0).conj.right (x 0)).sub ((h 2).conj.right (x 2))
  · exact ((h 0).conj.right (x 1)).add ((h 1).conj.right (x 2))

theorem adjLast {f : Profile → C3} (h : ∀ k, C j (fun v => f v k)) (x : C3) (k) :
    C j (fun v => adj x (f v) k) := by
  fin_cases k
  · exact ((h 0).scale (-star (x 1))).sub ((h 1).scale (star (x 2)))
  · exact ((h 0).scale (star (x 0))).sub ((h 2).scale (star (x 2)))
  · exact ((h 1).scale (star (x 0))).add ((h 2).scale (star (x 1)))

theorem lapSum {f : Profile → CubicSite → C3} {i}
    (h : ∀ k, C j (fun v => f v i k))
    (g : ∀ d k, C j (fun v => f v (nb i d) k)) (k) :
    C j (fun v => lap (f v) i k) :=
  C.sum Finset.univ (fun d _ => ((h k).sub (g d k)).scale (c19Weight d:ℂ))

theorem stepSum (q : Q) {x u : Profile → Q} {i} (a : Local j x i) (b : Local j u i)
    (c : ∀ d, Local j u (nb i d)) :
    Local j (fun v => nextRate q (x v) (u v)) i := by
  have m := lapSum (f:=fun v => dW q (u v)) (exteriorSum b q)
    (fun d => exteriorSum (c d) q)
  have l := lapSum (f:=fun v => (u v).chi) (fun k => (b k).1) (fun d k => (c d k).1)
  have p := densitySum (f:=fun v => (u v).psi i) (fun k => (b k).2) (q.psi i)
  have t := densitySum (f:=fun v => (u v).chi i) (fun k => (b k).1) (q.chi i)
  have w : R j (fun v => springWell (q.chi i) ((u v).chi i)) :=
    ((t.scale _).scale 3).div _
  intro k
  have e : C j (fun v => kickChi q (u v) i k) := by
    have r := adjFirst (f:=fun v => (u v).psi i) (fun l => (b l).2) (lap (W q) i) k
    have s := adjLast (f:=fun v => lap (dW q (u v)) i) m (q.psi i) k
    exact ((((p.add w).neg.cx.right _).add ((b k).1.scale _))).add
      (((r.add s).scale _).add ((l k).scale _))
  have f : C j (fun v => kickPsi q (u v) i k) := by
    have r := adjFirst (f:=fun v => (u v).chi i) (fun l => (b l).1) (lap (W q) i) k
    have s := adjLast (f:=fun v => lap (dW q (u v)) i) m (q.chi i) k
    exact (((t.add p).neg.cx.right _).add ((b k).2.scale _)).add ((r.add s).scale _)
  exact ⟨(((b k).1.scale 2).sub (a k).1).add (e.scale ((Wave.tick:ℂ)^2)),
    (((b k).2.scale 2).sub (a k).2).add (f.scale ((Wave.tick:ℂ)^2))⟩

theorem propagate (n : ℕ) {m : ℕ} {i} (h : i ∈ reach (tandem j) m) (hn : m+n ≤ 8) :
    Local j (fun v => tangent j v n) i := by
  induction n using Nat.twoStepInduction generalizing m i with
  | zero => exact start 0 h (by omega)
  | one => exact start 1 h (by omega)
  | more n a b =>
    simp only [tangent]
    exact stepSum _ (a h (by omega)) (b h (by omega)) (fun d => b (neighbor h d) (by omega))

theorem reflectStep (b : ℤ) (q x u : Q) :
    nextRate (viewed b q) (viewed b x) (viewed b u) = viewed b (nextRate q x u) := by
  have a (i) : lap (W (viewed b q)) i = lap (W q) (mirror b i) := mirrorLap b (W q) i
  have c (i) : lap (dW (viewed b q) (viewed b u)) i = lap (dW q u) (mirror b i) :=
    mirrorLap b (dW q u) i
  have e (i) : lap (viewed b u).chi i = lap u.chi (mirror b i) := mirrorLap b u.chi i
  apply congrArg₂ (fun p r => (⟨p,r⟩:Q)) <;> funext i k
  · simp only [advanceRow,kickPsi,a,c]
    rfl
  · simp only [advanceRow,kickChi,a,c,e]
    rfl

theorem reflectInput (j : CubicSite) (v : Profile) (n : ℕ) :
    input j n (v ∘ mirror (lateral j)) = viewed (lateral j) (input j n v) := by
  have a (i) : radialLaplacian infiniteGeometry (v ∘ mirror (lateral j)) i =
      radialLaplacian infiniteGeometry v (mirror (lateral j) i) := by
    unfold radialLaplacian
    apply Fintype.sum_equiv flipDir
    intro d
    simp only [Function.comp_apply,normalizedWeight,keepWeight,
      ← show nb = infiniteGeometry.neighbor from rfl,mirroredNeighbor]
  apply congrArg₂ (fun p r => (⟨p,r⟩:Q)) <;> funext i k <;>
    simp only [input,Function.comp_apply,psiInput,rotorInput,turnInput,
      densityInput,sameDepth,a]

theorem reflectedRate (j : CubicSite) (v : Profile) (n : ℕ) :
    tangent j (v ∘ mirror (lateral j)) n = viewed (lateral j) (tangent j v n) := by
  have ctrl (m) : viewed (lateral j) (control j m) = control j m := by
    have a := packetMirror exampleLaunch (Real.pi/3) (tandem j) (depth j)
      (s:=0) (b:=lateral j) (Or.inr rfl) m
    rw [tandemSymmetry] at a
    exact a.symm
  induction n using Nat.twoStepInduction with
  | zero => exact reflectInput j v 0
  | one => exact reflectInput j v 1
  | more n a b =>
    rw [tangent,tangent,a,b,← reflectStep,ctrl]

def side (j : CubicSite) (n : ℕ) (i : CubicSite) (v : Profile) :=
  ((tangent j v n).chi i 0 - (tangent j v n).chi (mirror (lateral j) i) 0)/2

theorem swap (j : CubicSite) (n : ℕ) (i : CubicSite) (v : Profile) :
    side j n i (v ∘ mirror (lateral j)) = -side j n i v := by
  simp only [side,reflectedRate,viewed,Function.comp_apply,twice]
  ring

theorem sidePhysical (j : CubicSite) (n : ℕ) (i : CubicSite) :
    side j n i c19SliceKernel = odd j n i := by
  rw [side,physical,PulseInteractions.actual]
  rfl

theorem inMirror {i : CubicSite} {m : ℕ} (h : i ∈ reach (tandem j) (m+1)) :
    mirror (lateral j) i ∈ reach (tandem j) (m+1) := by
  have sym : Dynamic.reflected (lateral j) (reach (tandem j) (m+1)) =
      reach (tandem j) (m+1) := OpticalReflection.screenSym (PulseTail.tandemShot j m)
  rw [← sym,flipMember]
  exact h

theorem sideSum {i : CubicSite} {m : ℕ} (h : i ∈ reach (tandem j) (m+1)) (n : ℕ)
    (hn : m+1+n ≤ 8) : C j (side j n i) :=
  (((propagate n h hn 0).1).sub ((propagate n (inMirror h) hn 0).1)).div 2

open LightDeflection.PulseInteractions (read multiplier)
abbrev finalField (j i : CubicSite) := launchField j 0 4 i

def lastRow (j i : CubicSite) (v : Profile) :=
  dotR (finalField j i) (side j 3 (back i) v) +
  dotR (PulseOverlap.z j i) (side j 3 (back i) v) -
  dotR (PulseInteractions.sample j i) (side j 4 i v)

def band (j : CubicSite) (n : ℤ) (v : Profile) :=
  read j n (fun i => dotR (finalField j i) (side j 4 i v))

def score (j : CubicSite) (v : Profile) :=
  band j 3 v + (9-PulseSlice.forwardRatio j)*band j 4 v +
    read j 5 (fun i => lastRow j i v)

theorem original (j : CubicSite) (far : depth j+6 < 0) :
    score j c19SliceKernel = PulseInteractions.test j := by
  have a : read j 3 (PulseInteractions.row3 j) = PulseSlice.band j 3 := by
    unfold PulseInteractions.read PulseSlice.band PulseSlice.layer
    apply Finset.sum_congr rfl
    intro i _
    split
    · next h =>
      have x : launchField j 0 4 i = PulseInteractions.output j i :=
        PulseRegulation.update j i 0 h.ge
      simp only [PulseSlice.contrast,PulseInteractions.row3,x,(PulseInteractions.split j i h.ge).2]
    · rfl
  have b (n : ℤ) : band j n c19SliceKernel = PulseSlice.band j n := by
    simp only [band,sidePhysical];rfl
  rw [← PulseInteractions.six j far,PulseInteractions.raw j far,a,
    ← (PulseInteractions.three j).2.1,score,b,b]
  refine congrArg (fun t : ℝ => PulseSlice.band j 3 + (9-PulseSlice.forwardRatio j)*PulseSlice.band j 4 + t) ?_
  unfold PulseInteractions.read PulseSlice.layer
  apply Finset.sum_congr rfl
  intro i _
  split
  · next h =>
    have e : odd j 4 i = PulseInteractions.lastWave j i := by
      rw [PulseOverlap.response j i h far,PulseSlice.feed,PulseInteractions.actual j (back i) 3,
        PulseInteractions.fifthLaw j i h]
      rfl
    simp only [lastRow,sidePhysical,e,PulseInteractions.actual,PulseInteractions.row5,finalField]
  · rfl

theorem readSum (n : ℤ) (f : CubicSite → Profile → ℝ)
    (a : ∀ i ∈ PulseFront.screen j 3, R j (f i)) :
    R j (fun v => read j n (fun i => f i v)) := by
  unfold PulseInteractions.read PulseSlice.layer
  apply R.sum
  intro i h
  split
  · exact (a i h).scale _
  · exact R.zero _

theorem scoreSum (j : CubicSite) : R j (score j) := by
  have b (n) : R j (band j n) := readSum n
    (fun i v => dotR (finalField j i) (side j 4 i v))
    (fun i h => (sideSum (m:=3) h 4 (by decide)).dot _)
  apply R.add ((b 3).add ((b 4).scale _))
  apply readSum 5 (lastRow j)
  intro i h
  have h' : back i ∈ reach (tandem j) (4+1) := neighbor (m:=4) h 14
  have a := sideSum h' 3 (by decide)
  exact ((a.dot _).add (a.dot _)).sub ((sideSum (m:=3) h 4 (by decide)).dot _)

def coeff (j l : CubicSite) := score j (point l)
theorem antisymmetric (j l : CubicSite) :
    coeff j (mirror (lateral j) l) = -coeff j l := by
  have e : point (mirror (lateral j) l) = point l ∘ mirror (lateral j) := by
    funext i
    have a : mirror (lateral j) l = i ↔ l = mirror (lateral j) i :=
      (show Function.Involutive (mirror (lateral j)) from twice _).eq_iff
    simp [point,a]
  have q (u v : ℂ) : dotR u (-v) = -dotR u v := by simp [dotR]
  have r (u v w : ℝ) : -u + -v - -w = -(u+v-w) := by ring
  have s (p : Prop) [Decidable p] (x : ℝ) : (if p then -x else 0) = -(if p then x else 0) := by split <;> simp
  simp only [coeff,e,score,band,PulseInteractions.read,PulseSlice.layer,lastRow,swap,q,r,
    mul_neg,s,Finset.sum_neg_distrib]
  ring

def left (j : CubicSite) := (domain j).filter (fun l => lateral l < lateral j)

theorem kernel (j : CubicSite) (far : depth j+6 < 0) :
    PulseInteractions.test j = ∑ l ∈ left j, greenDiff (lateral j) l * coeff j l := by
  have whole : PulseInteractions.test j = ∑ l ∈ domain j, c19SliceKernel l * coeff j l :=
    (original j far).symm.trans (scoreSum j)
  let b := lateral j
  let lower (i : CubicSite) := if lateral i < b then c19SliceKernel i * coeff j i else 0
  let upper (i : CubicSite) := if b < lateral i then c19SliceKernel i * coeff j i else 0
  have a : PulseInteractions.test j = (∑ i ∈ domain j, lower i) +
      ∑ i ∈ domain j, upper i := by
    rw [whole,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold lower upper
    rcases lt_trichotomy (lateral i) b with h|h|h
    · simp [h,not_lt.mpr h.le]
    · have k := antisymmetric j i
      rw [fixedMirror h] at k
      simp [h,show coeff j i = 0 by linarith only [k]]
    · simp [h,not_lt.mpr h.le]
  have u : (∑ i ∈ domain j, upper i) = ∑ i ∈ domain j, upper (mirror b i) := by
    have sym : Dynamic.reflected b (domain j) = domain j :=
      OpticalReflection.screenSym (PulseTail.tandemShot j 8)
    conv_lhs => arg 1; rw [← sym]
    rw [Dynamic.reflected,Finset.sum_image (Function.Involutive.injective (twice _)).injOn]
  rw [a,u,← Finset.sum_add_distrib,left,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  have e : b < lateral (mirror b i) ↔ lateral i < b := by simp [lateral,mirror];omega
  simp only [lower,upper,e,b,antisymmetric,greenDiff]
  split <;> ring

theorem weightPos (j : CubicSite) (hj : 0 < lateral j) {i} (h : i ∈ left j) :
    0 < greenDiff (lateral j) i :=
  sub_pos.mpr (greenOrder hj i (Finset.mem_filter.mp h).2)

/-- Recombine before comparing to the old negative estimate. -/
theorem excess (j : CubicSite) (far : depth j+6 < 0) :
    PulseRatio.adjustment j - (-PulseOverlap.balance j 9) =
      ∑ l ∈ left j, greenDiff (lateral j) l * coeff j l := by
  rw [← kernel j far,PulseRatio.combined j far]; ring

theorem overcome (j : CubicSite) (far : depth j+6 < 0) (ω : ℝ) :
    Joint.slopeAt (PulseTail.tandemShot j 3) ω (PulseRecord.span j) < 0 ↔
      0 < ∑ l ∈ left j, greenDiff (lateral j) l * coeff j l := by
  rw [PulseInteractions.inward j far,kernel j far]

/-- Redistribute a site's coefficient along the C19 bonds. Even for
    mirrored sites the point-source contribution has to be retained. -/
def stencil (i k : CubicSite) : ℝ :=
  ∑ d : C19Neighbor, normalizedWeight d *
    ((if k = i then (1:ℝ) else 0) - (if k = nb i d then 1 else 0))

def halfStencil (b : ℤ) (i k : CubicSite) :=
  stencil i k - stencil i (mirror b k)

theorem exactStencil (j : CubicSite) (hj : 0 < lateral j) (i : CubicSite)
    (hi : lateral i < lateral j) (inside : i ∈ reach (tandem j) 8) :
    ∑ k ∈ left j, greenDiff (lateral j) k * halfStencil (lateral j) i k =
      if i = 0 then 1 else 0 := by
  let b := lateral j
  have entry' (k : CubicSite) (h : k ∈ domain j) :
      (∑ l ∈ left j, greenDiff b l *
        ((if l = k then (1:ℝ) else 0) - (if mirror b l = k then 1 else 0))) =
      greenDiff b k := by
    have e (l) : mirror b l = k ↔ l = mirror b k :=
      (show Function.Involutive (mirror b) from twice _).eq_iff
    have t : mirror b k ∈ domain j := inMirror (m:=8) h
    rw [show (∑ l ∈ left j, greenDiff b l *
        ((if l = k then (1:ℝ) else 0) - (if mirror b l = k then 1 else 0))) =
        (if k ∈ left j then greenDiff b k else 0) -
        (if mirror b k ∈ left j then greenDiff b (mirror b k) else 0) by
          simp [mul_sub,Finset.sum_sub_distrib,e,mul_ite]]
    have eq : lateral (mirror b k) = 2*b-lateral k := by simp [lateral,mirror];ring
    have p : lateral j = b := rfl
    rcases lt_trichotomy (lateral k) b with l|l|l
    · simp [left,h,t,p,l,show ¬ lateral (mirror b k) < b by omega]
    · simp [left,p,l,fixedMirror l]
      simp [greenDiff,fixedMirror l]
    · simp [left,h,t,p,not_lt.mpr l.le,show lateral (mirror b k) < b by omega,
        greenDiff,twice]
  rw [← greenEquation hj i hi]
  simp only [halfStencil,stencil,← Finset.sum_sub_distrib,Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold radialLaplacian
  apply Finset.sum_congr rfl
  intro d _
  have a := entry' i (reachMono _ (by decide : 8 ≤ 9) inside)
  have c := entry' (nb i d) (neighbor inside d)
  change _ = normalizedWeight d * (greenDiff b i - greenDiff b (nb i d))
  rw [← a,← c,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  dsimp only [b]
  ring

def region (j : CubicSite) := (reach (tandem j) 8).filter (fun l => lateral l < lateral j)
abbrev Inner (j : CubicSite) := ↥(region j)

theorem nested (i : Inner j) : i.val ∈ left j := by
  obtain ⟨a,b⟩ := Finset.mem_filter.mp i.property
  exact Finset.mem_filter.mpr ⟨reachMono _ (by decide : 8 ≤ 9) a,b⟩

theorem sideLt (i : Inner j) : lateral i.val < lateral j :=
  (Finset.mem_filter.mp i.property).2

def spread (x : Inner j → ℝ) (k : CubicSite) :=
  ∑ i : Inner j, x i * ((if i.val = k then (1:ℝ) else 0) -
    (if mirror (lateral j) i.val = k then 1 else 0))

theorem spreadInner (x : Inner j → ℝ) (i : Inner j) : spread x i.val = x i := by
  have e (l : Inner j) : mirror (lateral j) l.val ≠ i.val := by
    have a := sideLt i
    have b := sideLt l
    intro h
    rw [← h] at a
    simp [lateral,mirror] at a b
    omega
  simp [spread,e,mul_ite]

theorem spreadRange (x : Inner j → ℝ) (k : CubicSite) :
    spread x k = 0 ∨ (∃ i : Inner j, i.val = k ∧ spread x k = x i) ∨
      ∃ i : Inner j, mirror (lateral j) i.val = k ∧ spread x k = -x i := by
  by_cases a : ∃ i : Inner j, i.val = k
  · obtain ⟨i,rfl⟩ := a
    exact Or.inr (Or.inl ⟨i,rfl,spreadInner x i⟩)
  push Not at a
  by_cases b : ∃ i : Inner j, mirror (lateral j) i.val = k
  · obtain ⟨i,rfl⟩ := b
    refine Or.inr (Or.inr ⟨i,rfl,?_⟩)
    have h := Function.Involutive.injective (twice (lateral j))
    simp [spread,a,h.eq_iff,mul_ite]
  push Not at b
  left
  simp [spread,a,b]

theorem row (x : Inner j → ℝ) (i : Inner j) :
    (∑ k : Inner j, halfStencil (lateral j) i.val k.val * x k) =
      ∑ d : C19Neighbor, normalizedWeight d * (x i - spread x (nb i.val d)) := by
  conv_rhs => rw [← spreadInner x i]
  simp only [halfStencil,stencil,← Finset.sum_sub_distrib,Finset.sum_mul,spread,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro k _
  ring


def op {α : Type} [Fintype α] (a : α → α → ℝ) : (α → ℝ) →ₗ[ℝ] (α → ℝ) where
  toFun x i := ∑ k, a i k * x k
  map_add' x y := by funext i; simp [mul_add,Finset.sum_add_distrib]
  map_smul' r x := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

def mat (j : CubicSite) (i k : Inner j) := halfStencil (lateral j) i.val k.val

theorem injective (j : CubicSite) : Function.Injective (op (mat j)) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x h
  funext p
  change x p = 0
  by_contra ne
  obtain ⟨k,_,top⟩ := Finset.univ.exists_max_image (fun i => |x i|)
    ⟨p,Finset.mem_univ _⟩
  let peaks := Finset.univ.filter (fun i => |x i| = |x k|)
  obtain ⟨i,hi,highest⟩ := peaks.exists_max_image (fun i => depth i.val)
    ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  have tie := (Finset.mem_filter.mp hi).2
  have pos : 0 < |x i| := by rw [tie]; exact (abs_pos.mpr ne).trans_le (top p (Finset.mem_univ _))
  have cap (l) : |spread x l| ≤ |x i| := by
    rw [tie]
    rcases spreadRange x l with z|⟨r,_,v⟩|⟨r,_,v⟩
    · rw [z,abs_zero];exact abs_nonneg _
    · rw [v];exact top r (Finset.mem_univ _)
    · rw [v,abs_neg];exact top r (Finset.mem_univ _)
  have eq := congrFun h i
  change ∑ l, halfStencil (lateral j) i.val l.val * x l = 0 at eq
  rw [row] at eq
  have w (d) : 0 < normalizedWeight d := by
    unfold normalizedWeight;exact div_pos (wPos _) (by norm_num)
  have next : x i = spread x (lead i.val) := by
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ (w 17).ne'
    rw [mul_zero]
    rcases le_total 0 (x i) with a|a
    · apply (Finset.sum_eq_zero_iff_of_nonneg _).mp eq 17 (Finset.mem_univ _)
      intro d _
      apply mul_nonneg (w d).le
      have t := (abs_le.mp (cap (nb i.val d))).2
      rw [abs_of_nonneg a] at t
      exact sub_nonneg.mpr t
    · apply (Finset.sum_eq_zero_iff_of_nonpos _).mp eq 17 (Finset.mem_univ _)
      intro d _
      apply mul_nonpos_of_nonneg_of_nonpos (w d).le
      have t := (abs_le.mp (cap (nb i.val d))).1
      rw [abs_of_nonpos a,neg_neg] at t
      exact sub_nonpos.mpr t
  rcases spreadRange x (lead i.val) with z|⟨r,v,u⟩|⟨r,v,u⟩
  · rw [next,z,abs_zero] at pos
    exact lt_irrefl _ pos
  · have a := highest r (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [← u,← next,tie]⟩)
    rw [v,leadDepth] at a;omega
  · have a := highest r (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [← abs_neg,← u,← next,tie]⟩)
    have b := congrArg depth v
    rw [sameDepth,leadDepth] at b
    omega

theorem transpose {α : Type} [Fintype α] (a : α → α → ℝ)
    (h : Function.Injective (op a)) :
    Function.Bijective (op (fun i k => a k i)) := by
  have m : Function.Injective (op (fun i k => a k i)) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x z
    funext i
    classical
    obtain ⟨y,hy⟩ := LinearMap.injective_iff_surjective.mp h
      (fun r => if r = i then (1:ℝ) else 0)
    have u : (∑ r, x r * op a y r) = ∑ r, op (fun s t => a t s) x r * y r := by
      change (∑ r, x r * ∑ k, a r k * y k) = ∑ r, (∑ k, a k r * x k) * y r
      simp only [Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hy,z] at u
    simpa [mul_ite] using u
  exact ⟨m,LinearMap.injective_iff_surjective.mp m⟩

noncomputable def correction (j : CubicSite) : Inner j → ℝ :=
  ((transpose (mat j) (injective j)).2 (fun k => coeff j k.val)).choose

def residue (j : CubicSite) (k : CubicSite) :=
  coeff j k - ∑ i : Inner j, halfStencil (lateral j) i.val k * correction j i

theorem cancel (j : CubicSite) (k : Inner j) : residue j k.val = 0 := by
  apply sub_eq_zero.mpr
  exact (congrFun (((transpose (mat j) (injective j)).2
    (fun k => coeff j k.val)).choose_spec) k).symm

def edge (j : CubicSite) := left j \ region j
def pole (j : CubicSite) :=
  ∑ i : Inner j, (if i.val = 0 then (1:ℝ) else 0) * correction j i

theorem boundary (j : CubicSite) (hj : 0 < lateral j) (far : depth j+6 < 0) :
    PulseInteractions.test j = pole j +
      ∑ k ∈ edge j, greenDiff (lateral j) k * residue j k := by
  have sub : region j ⊆ left j := fun i h => nested (j:=j) ⟨i,h⟩
  have z : ∑ k ∈ region j, greenDiff (lateral j) k * residue j k = 0 :=
    Finset.sum_eq_zero fun k h => by rw [show residue j k = 0 from cancel j ⟨k,h⟩,mul_zero]
  have a := Finset.sum_sdiff (f:=fun k => greenDiff (lateral j) k * residue j k) sub
  rw [z,add_zero] at a
  rw [kernel j far,edge,a]
  simp only [residue,mul_sub,Finset.sum_sub_distrib]
  suffices (∑ k ∈ left j, greenDiff (lateral j) k *
      ∑ i : Inner j, halfStencil (lateral j) i.val k * correction j i) = pole j by
    rw [this];ring
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm,pole]
  apply Finset.sum_congr rfl
  intro i _
  simp only [← mul_assoc,← Finset.sum_mul]
  rw [exactStencil j hj _ (sideLt i) (Finset.mem_filter.mp i.property).1]

theorem offPole (j : CubicSite) (h : (0:CubicSite) ∉ reach (tandem j) 8) : pole j = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have n : i.val ≠ 0 := fun e => h (e ▸ (Finset.mem_filter.mp i.property).1)
  rw [ite_eq_right n,zero_mul]

theorem clearance (j : CubicSite) (hj : 0 < lateral j) (far : depth j+6 < 0) :
    PulseRatio.adjustment j = -PulseOverlap.balance j 9 + pole j +
      ∑ k ∈ edge j, greenDiff (lateral j) k * residue j k := by
  linarith only [PulseRatio.combined j far,boundary j hj far]

theorem inward (j : CubicSite) (hj : 0 < lateral j) (far : depth j+6 < 0)
    (ω : ℝ) (p : 0 ≤ pole j) (a : ∀ k ∈ edge j, 0 ≤ residue j k)
    (strict : 0 < pole j ∨ ∃ k ∈ edge j, 0 < residue j k) :
    Joint.slopeAt (PulseTail.tandemShot j 3) ω (PulseRecord.span j) < 0 := by
  rw [PulseInteractions.inward j far,boundary j hj far]
  have h (k) (hk : k ∈ edge j) := weightPos j hj (Finset.mem_sdiff.mp hk).1
  have g (k) (hk : k ∈ edge j) := mul_nonneg (h k hk).le (a k hk)
  rcases strict with b|⟨k,hk,t⟩
  · exact add_pos_of_pos_of_nonneg b (Finset.sum_nonneg g)
  · exact add_pos_of_nonneg_of_pos p (Finset.sum_pos' g ⟨k,hk,mul_pos (h k hk) t⟩)

/-- An exterior point input cannot reach the measured field in this record.
    The extra shell in domain accounts for the point term in densityInput. -/
def quiet (u : Q) (i : CubicSite) := u.chi i = 0 ∧ u.psi i = 0

theorem quietStep {x u : Q} {i} (q : Q) (a : quiet x i) (b : quiet u i)
    (c : ∀ d, quiet u (nb i d)) : quiet (nextRate q x u) i := by
  have w (l) (h : quiet u l) : dW q u l = 0 := by
    funext k
    fin_cases k <;> simp [dW,wedge,h.1,h.2]
  have t : lap (dW q u) i = 0 := by
    funext k
    simp only [lap,scalarC19Laplacian,← show nb = infiniteGeometry.neighbor from rfl,
      w i b,fun d => w _ (c d),sub_self,mul_zero,Finset.sum_const_zero]
    rfl
  have l : lap u.chi i = 0 := by
    funext k
    simp only [lap,scalarC19Laplacian,← show nb = infiniteGeometry.neighbor from rfl,
      b.1,fun d => (c d).1,sub_self,mul_zero,Finset.sum_const_zero]
    rfl
  have e (v : C3) : rho v 0 = 0 := by simp [rho,dotR]
  have g (v : C3) : adj 0 v = 0 ∧ adj v 0 = 0 := by
    constructor <;> funext k <;> fin_cases k <;> simp [adj]
  constructor <;> funext k <;>
    simp [nextRate,advanceRow,kickChi,kickPsi,a.1,a.2,b.1,b.2,t,l,springWell,e,
      fun v => (g v).1,fun v => (g v).2]

theorem quietInput {k} (off : k ∉ reach (tandem j) 8) (n : ℕ)
    {m : ℕ} {i} (h : i ∈ reach (tandem j) m) (hm : m ≤ 7) :
    quiet (input j n (point k)) i := by
  have z : point k i = 0 := ite_eq_right (fun (e : k = i) => off (e.symm ▸ reachMono _ (by omega : m ≤ 8) h))
  have p (d) : point k (nb i d) = 0 :=
    ite_eq_right (fun (e : k = nb i d) => off (e.symm ▸ reachMono _ (by omega : m+1 ≤ 8) (neighbor h d)))
  have a : radialLaplacian infiniteGeometry (point k) i = 0 := by
    simp [radialLaplacian,← show nb = infiniteGeometry.neighbor from rfl,p,z]
  constructor <;> funext r <;> simp [input,psiInput,rotorInput,turnInput,densityInput,z,a]

theorem quietAt {k} (off : k ∉ reach (tandem j) 8) (n : ℕ)
    {m : ℕ} {i} (h : i ∈ reach (tandem j) m) (hn : m+n ≤ 7) :
    quiet (tangent j (point k) n) i := by
  induction n using Nat.twoStepInduction generalizing m i with
  | zero => exact quietInput off 0 h (by omega)
  | one => exact quietInput off 1 h (by omega)
  | more n a b =>
    rw [tangent]
    exact quietStep _ (a h (by omega)) (b h (by omega)) (fun d => b (neighbor h d) (by omega))

theorem outside (j k : CubicSite) (off : k ∉ reach (tandem j) 8) : coeff j k = 0 := by
  have s {m : ℕ} {i} (h : i ∈ reach (tandem j) (m+1)) (n : ℕ) (hn : m+1+n ≤ 7) :
      side j n i (point k) = 0 := by
    rw [side,(quietAt off n h hn).1,(quietAt off n (inMirror h) hn).1,sub_self,zero_div]
  have z (i : CubicSite) (h : i ∉ reach (tandem j) 3) :
      finalField j i = 0 ∧ PulseOverlap.z j i = 0 :=
    ⟨(Carrier.silent (setup j) 0 (N:=3) h 3 le_rfl).2,
     (Carrier.silent (setup j) 0 (N:=2) (around h 14) 2 le_rfl).2⟩
  have a (i) : dotR (finalField j i) (side j 4 i (point k)) = 0 := by
    by_cases h : i ∈ reach (tandem j) 3
    · simp [s (m:=2) h 4 (by decide),dotR]
    · simp [(z i h).1,dotR]
  have b (i) : lastRow j i (point k) = 0 := by
    by_cases h : i ∈ reach (tandem j) 3
    · have e : back i ∈ reach (tandem j) (3+1) := neighbor h 14
      simp [lastRow,s (m:=2) h 4 (by decide),s e 3 (by decide),dotR]
    · simp [lastRow,PulseInteractions.sample,(z i h).1,(z i h).2,dotR]
  simp [coeff,score,band,PulseInteractions.read,PulseSlice.layer,a,b]

theorem edgeLaw (j : CubicSite) {k} (hk : k ∈ edge j) :
    residue j k = ∑ i : Inner j, (-halfStencil (lateral j) i.val k) * correction j i := by
  have a := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hk).1).2
  have h : k ∉ reach (tandem j) 8 :=
    fun z => (Finset.mem_sdiff.mp hk).2 (Finset.mem_filter.mpr ⟨z,a⟩)
  simp only [residue,outside j k h,zero_sub,neg_mul,Finset.sum_neg_distrib]

theorem couplingNonneg (j : CubicSite) {k} (hk : k ∈ edge j) (i : Inner j) :
    0 ≤ -halfStencil (lateral j) i.val k := by
  have a := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hk).1).2
  have b := sideLt i
  have n : k ≠ i.val := fun eq => (Finset.mem_sdiff.mp hk).2 (eq.symm ▸ i.property)
  have r : lateral (mirror (lateral j) k) = 2*lateral j - lateral k := by
    simp [lateral,mirror]; ring
  have q : mirror (lateral j) k ≠ i.val := fun e => by rw [e] at r; omega
  have z (d) : mirror (lateral j) k ≠ nb i.val d := by
    intro eq
    have m : lateral j < lateral (nb i.val d) := by rw [← eq,r]; omega
    have v : c19Coord 1 d-c19Coord 2 d ≤ 2 ∧
        (c19Coord 1 d-c19Coord 2 d = 2 → d = 16) :=
      (show ∀ d, c19Coord 1 d-c19Coord 2 d ≤ 2 ∧
        (c19Coord 1 d-c19Coord 2 d = 2 → d = 16) by decide) d
    simp only [lateral,stepAt] at b m
    have t : d = 16 := v.2 (by omega)
    subst d
    have w : nb i.val 16 = mirror (lateral j) i.val := by
      funext l
      fin_cases l <;> norm_num [mirror,lateral,stepAt,c19Coord] <;> omega
    exact n ((Function.Involutive.injective (twice _)) (eq.trans w))
  simp only [halfStencil,stencil,ite_eq_right n,ite_eq_right q,ite_eq_right (z _),
    sub_self,mul_zero,Finset.sum_const_zero,sub_zero,neg_nonneg]
  apply Finset.sum_nonpos
  intro d _
  apply mul_nonpos_of_nonneg_of_nonpos (div_nonneg (wPos d).le (by norm_num))
  split <;> norm_num

/-- Positive source weights on the interior boundary and at the pole. -/
def weight (j : CubicSite) (i : Inner j) :=
  (if i.val = 0 then (1:ℝ) else 0) +
    ∑ k ∈ edge j, greenDiff (lateral j) k * (-halfStencil (lateral j) i.val k)

theorem weightNonneg (j : CubicSite) (hj : 0 < lateral j) (i : Inner j) :
    0 ≤ weight j i :=
  add_nonneg (by split <;> norm_num) (Finset.sum_nonneg fun k h =>
    mul_nonneg (weightPos j hj (Finset.mem_sdiff.mp h).1).le (couplingNonneg j h i))

theorem allTerms (j : CubicSite) (hj : 0 < lateral j) (far : depth j+6 < 0) :
    PulseInteractions.test j = ∑ i : Inner j, weight j i * correction j i := by
  rw [boundary j hj far]
  unfold weight pole
  simp only [add_mul,Finset.sum_add_distrib,Finset.sum_mul]
  apply congrArg (_ + ·)
  rw [Finset.sum_comm (s:=Finset.univ)]
  apply Finset.sum_congr rfl
  intro k h
  rw [edgeLaw j h,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

theorem weightEq (j : CubicSite) (hj : 0 < lateral j) :
    weight j = op (mat j) (fun i => greenDiff (lateral j) i.val) := by
  funext i
  have sub : region j ⊆ left j := fun k h => nested (j:=j) ⟨k,h⟩
  have a := Finset.sum_sdiff (f:=fun k => greenDiff (lateral j) k *
    halfStencil (lateral j) i.val k) sub
  rw [exactStencil j hj _ (sideLt i) (Finset.mem_filter.mp i.property).1,
    Finset.sum_subtype (region j) (p:=fun k => k ∈ region j) (fun k => Iff.rfl)] at a
  unfold weight edge
  simp only [mul_neg,Finset.sum_neg_distrib]
  rw [← a,add_right_comm,add_neg_cancel,zero_add]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem positiveMass (j : CubicSite) (hj : 0 < lateral j) :
    0 < ∑ i : Inner j, weight j i := by
  have a : j ∈ reach (tandem j) 0 := by simp [reach,tandem]
  have b : nb j 3 ∈ region j :=
    Finset.mem_filter.mpr ⟨reachMono _ (by decide : 0+1 ≤ 8) (neighbor a 3),
      by norm_num [lateral,stepAt,c19Coord]⟩
  let i : Inner j := ⟨nb j 3,b⟩
  apply Finset.sum_pos' (fun k _ => weightNonneg j hj k)
  by_contra! h
  have z : weight j = 0 := funext fun k => le_antisymm (h k (Finset.mem_univ _)) (weightNonneg j hj k)
  rw [weightEq j hj,← map_zero (op (mat j))] at z
  have e : greenDiff (lateral j) i.val = 0 := congrFun (injective j z) i
  exact (weightPos j hj (nested i)).ne' e


/-- The sign of the combined response is the sign of a genuine weighted
    mean. A sign change requires at least one contributing site of that sign. -/
theorem bracket (j : CubicSite) (hj : 0 < lateral j) (far : depth j+6 < 0) :
    ∃ i k : Inner j, 0 < weight j i ∧ 0 < weight j k ∧
      correction j i ≤ PulseInteractions.test j / (∑ l : Inner j, weight j l) ∧
      PulseInteractions.test j / (∑ l : Inner j, weight j l) ≤ correction j k := by
  let active := Finset.univ.filter (fun i : Inner j => 0 < weight j i)
  have ex : active.Nonempty := by
    by_contra h
    exact (positiveMass j hj).not_ge (Finset.sum_nonpos fun i hi =>
      le_of_not_gt fun p => h ⟨i,Finset.mem_filter.mpr ⟨hi,p⟩⟩)
  obtain ⟨i,hi,l⟩ := active.exists_min_image (correction j) ex
  obtain ⟨k,hk,u⟩ := active.exists_max_image (correction j) ex
  refine ⟨i,k,(Finset.mem_filter.mp hi).2,(Finset.mem_filter.mp hk).2,?_⟩
  rw [le_div_iff₀ (positiveMass j hj),div_le_iff₀ (positiveMass j hj),allTerms j hj far,
    Finset.mul_sum,Finset.mul_sum]
  constructor <;> apply Finset.sum_le_sum <;> intro m hm
  · rcases (weightNonneg j hj m).eq_or_lt with e|e
    · rw [← e,zero_mul,mul_zero]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (l m (Finset.mem_filter.mpr ⟨hm,e⟩)) e.le
  · rcases (weightNonneg j hj m).eq_or_lt with e|e
    · rw [← e,zero_mul,mul_zero]
    rw [mul_comm (correction j k)]
    exact mul_le_mul_of_nonneg_left (u m (Finset.mem_filter.mpr ⟨hm,e⟩)) e.le

theorem inwardWitness (j : CubicSite) (hj : 0 < lateral j) (far : depth j+6 < 0)
    (ω : ℝ) (h : Joint.slopeAt (PulseTail.tandemShot j 3) ω (PulseRecord.span j) < 0) :
    ∃ i : Inner j, 0 < weight j i ∧ 0 < correction j i := by
  obtain ⟨_,k,_,p,_,a⟩ := bracket j hj far
  exact ⟨k,p,lt_of_lt_of_le (div_pos ((PulseInteractions.inward j far ω).mp h)
    (positiveMass j hj)) a⟩

end LightDeflection.PulseSource
