import LightDeflection.PulseBalance
noncomputable section
namespace LightDeflection.PulseDistance
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.PulseWake (control odd)
open LightDeflection.PulseInteractions (rates nextRate)
open LightDeflection.Joint
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open scoped LeanEinstein.Stage2
open LightDeflection.PulseSource (Profile point input tangent side densityInput turnInput rotorInput psiInput neighbor inMirror)
set_option maxHeartbeats 720000

/- Generalize the fixed nine-layer expansion of PulseSource to an
arbitrary patch. Use the same seed, tangent and reflection theorems. -/
/-- A linear expansion at the *same* control history. -/
def R (D : Patch) (f : Profile → ℝ) :=
  f c19SliceKernel = ∑ l ∈ D, c19SliceKernel l * f (point l)
def C (D : Patch) (f : Profile → ℂ) :=
  f c19SliceKernel = ∑ l ∈ D, (c19SliceKernel l:ℂ) * f (point l)
variable {D : Patch} {j : CubicSite}

theorem R.add {f g} (a : R D f) (b : R D g) : R D (fun v => f v + g v) := by
  simp only [R,mul_add,Finset.sum_add_distrib];rw [a,b]
theorem R.sub {f g} (a : R D f) (b : R D g) : R D (fun v => f v - g v) := by
  simp only [R,mul_sub,Finset.sum_sub_distrib];rw [a,b]
theorem R.scale {f} (a : R D f) (x : ℝ) : R D (fun v => x * f v) := by
  simp only [R];rw [a,Finset.mul_sum];exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
theorem R.neg {f} (a : R D f) : R D (fun v => -f v) := by
  simp only [R,mul_neg,Finset.sum_neg_distrib];rw [a]
theorem R.div {f} (a : R D f) (x : ℝ) : R D (fun v => f v / x) := by
  simp only [R,← mul_div_assoc,← Finset.sum_div];rw [a]
theorem R.sum {ι : Type} (s : Finset ι) {f : ι → Profile → ℝ}
    (a : ∀ i ∈ s, R D (f i)) : R D (fun v => ∑ i ∈ s, f i v) := by
  simp only [R,Finset.mul_sum]
  rw [Finset.sum_comm (s:=D)]
  exact Finset.sum_congr rfl a
theorem R.zero (D) : R D (fun _ => 0) := by simp [R]
theorem R.cx {f} (a : R D f) : C D (fun v => ↑(f v)) := by
  simp only [C];rw [a,Complex.ofReal_sum];simp
theorem C.add {f g} (a : C D f) (b : C D g) : C D (fun v => f v + g v) := by
  simp only [C,mul_add,Finset.sum_add_distrib];rw [a,b]
theorem C.sub {f g} (a : C D f) (b : C D g) : C D (fun v => f v - g v) := by
  simp only [C,mul_sub,Finset.sum_sub_distrib];rw [a,b]
theorem C.scale {f} (a : C D f) (x : ℂ) : C D (fun v => x * f v) := by
  simp only [C];rw [a,Finset.mul_sum];exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
theorem C.right {f} (a : C D f) (x : ℂ) : C D (fun v => f v * x) := by
  simp only [C,← mul_assoc,← Finset.sum_mul];rw [a]
theorem C.neg {f} (a : C D f) : C D (fun v => -f v) := by
  simp only [C,mul_neg,Finset.sum_neg_distrib];rw [a]
theorem C.div {f} (a : C D f) (x : ℂ) : C D (fun v => f v / x) := by
  simp only [C,← mul_div_assoc,← Finset.sum_div];rw [a]
theorem C.conj {f} (a : C D f) : C D (fun v => star (f v)) := by
  simp only [C];rw [a,star_sum];simp
theorem C.dot {f} (a : C D f) (x : ℂ) : R D (fun v => dotR x (f v)) := by
  have h := a.conj.scale x
  simp only [C] at h
  simp only [R,dotR]
  rw [h,Complex.re_sum];simp
theorem C.sum {ι : Type} (s : Finset ι) {f : ι → Profile → ℂ}
    (a : ∀ i ∈ s, C D (f i)) : C D (fun v => ∑ i ∈ s, f i v) := by
  simp only [C,Finset.mul_sum]
  rw [Finset.sum_comm (s:=D)]
  exact Finset.sum_congr rfl a
theorem C.zero (D) : C D (fun _ => 0) := by simp [C]

theorem entry (i : CubicSite) (h : i ∈ D) : R D (fun v => v i) := by
  simp [R,point,mul_ite,h]
theorem start {m L : ℕ} (n : ℕ) {i : CubicSite} (h : i ∈ reach (tandem j) m) (hm : m ≤ L) (k : Fin 3) :
    C (reach (tandem j) (L+1)) (fun v => (input j n v).chi i k) ∧ C (reach (tandem j) (L+1)) (fun v => (input j n v).psi i k) := by
  let D := reach (tandem j) (L+1)
  have a := entry i (D:=D) (reachMono _ (by omega : m ≤ L+1) h)
  have b : R D (fun v => radialLaplacian infiniteGeometry v i) := by
    unfold radialLaplacian
    apply R.sum
    intro d _
    exact (a.sub (entry (nb i d) (reachMono _ (by omega : m+1 ≤ L+1) (neighbor h d)))).scale _
  have p : R D (fun v => densityInput v i) := (a.scale _).add ((b.scale _).div _)
  have t : R D (fun v => turnInput v i) := ((((a.scale _).add p).scale _).div _).neg
  have r : C D (fun v => rotorInput v i) := t.cx.add (((t.scale _).div _).cx.right _)
  have s : C D (fun v => psiInput v i n) := ((r.scale _).right _).add ((p.div _).cx.scale _)
  by_cases e : depth i ≤ depth j
  · simp only [input,e,ite_true]; exact ⟨C.zero _,C.zero _⟩
  simp only [input,ite_eq_right e]
  refine ⟨(a.neg.cx.right _).scale _,?_⟩
  by_cases l : k = 2
  · simpa only [ite_eq_left l] using s
  · simp only [ite_eq_right l];exact C.zero _

open LightDeflection.PulseInteractions (rho dW springWell kickPsi kickChi)
def Local (D : Patch) (x : Profile → Q) (i : CubicSite) :=
  ∀ k, C D (fun v => (x v).chi i k) ∧ C D (fun v => (x v).psi i k)

theorem densitySum {f : Profile → C3} (h : ∀ k, C D (fun v => f v k)) (x : C3) :
    R D (fun v => rho x (f v)) :=
  R.sum Finset.univ (fun k _ => ((h k).dot (x k)).scale 2)

theorem exteriorSum {x : Profile → Q} {i} (h : Local D x i) (q : Q) (k) :
    C D (fun v => dW q (x v) i k) := by
  have t (r s : Fin 3) := ((((h r).1.right (q.psi i s)).sub
    ((h s).1.right (q.psi i r))).add
    (((h s).2.scale (q.chi i r)).sub ((h r).2.scale (q.chi i s))))
  fin_cases k
  · exact t 0 1
  · exact t 0 2
  · exact t 1 2

theorem adjFirst {f : Profile → C3} (h : ∀ k, C D (fun v => f v k)) (x : C3) (k) :
    C D (fun v => adj (f v) x k) := by
  fin_cases k
  · exact ((h 1).conj.neg.right (x 0)).sub ((h 2).conj.right (x 1))
  · exact ((h 0).conj.right (x 0)).sub ((h 2).conj.right (x 2))
  · exact ((h 0).conj.right (x 1)).add ((h 1).conj.right (x 2))

theorem adjLast {f : Profile → C3} (h : ∀ k, C D (fun v => f v k)) (x : C3) (k) :
    C D (fun v => adj x (f v) k) := by
  fin_cases k
  · exact ((h 0).scale (-star (x 1))).sub ((h 1).scale (star (x 2)))
  · exact ((h 0).scale (star (x 0))).sub ((h 2).scale (star (x 2)))
  · exact ((h 1).scale (star (x 0))).add ((h 2).scale (star (x 1)))

theorem lapSum {f : Profile → CubicSite → C3} {i}
    (h : ∀ k, C D (fun v => f v i k))
    (g : ∀ d k, C D (fun v => f v (nb i d) k)) (k) :
    C D (fun v => lap (f v) i k) :=
  C.sum Finset.univ (fun d _ => ((h k).sub (g d k)).scale (c19Weight d:ℂ))

theorem stepSum (q : Q) {x u : Profile → Q} {i} (a : Local D x i) (b : Local D u i)
    (c : ∀ d, Local D u (nb i d)) :
    Local D (fun v => nextRate q (x v) (u v)) i := by
  have m := lapSum (f:=fun v => dW q (u v)) (exteriorSum b q)
    (fun d => exteriorSum (c d) q)
  have l := lapSum (f:=fun v => (u v).chi) (fun k => (b k).1) (fun d k => (c d k).1)
  have p := densitySum (f:=fun v => (u v).psi i) (fun k => (b k).2) (q.psi i)
  have t := densitySum (f:=fun v => (u v).chi i) (fun k => (b k).1) (q.chi i)
  have w : R D (fun v => springWell (q.chi i) ((u v).chi i)) :=
    ((t.scale _).scale 3).div _
  intro k
  have e : C D (fun v => kickChi q (u v) i k) := by
    have r := adjFirst (f:=fun v => (u v).psi i) (fun l => (b l).2) (lap (W q) i) k
    have s := adjLast (f:=fun v => lap (dW q (u v)) i) m (q.psi i) k
    exact ((((p.add w).neg.cx.right _).add ((b k).1.scale _))).add
      (((r.add s).scale _).add ((l k).scale _))
  have f : C D (fun v => kickPsi q (u v) i k) := by
    have r := adjFirst (f:=fun v => (u v).chi i) (fun l => (b l).1) (lap (W q) i) k
    have s := adjLast (f:=fun v => lap (dW q (u v)) i) m (q.chi i) k
    exact (((t.add p).neg.cx.right _).add ((b k).2.scale _)).add ((r.add s).scale _)
  exact ⟨(((b k).1.scale 2).sub (a k).1).add (e.scale ((Wave.tick:ℂ)^2)),
    (((b k).2.scale 2).sub (a k).2).add (f.scale ((Wave.tick:ℂ)^2))⟩

theorem propagate (n : ℕ) {m L : ℕ} {i} (h : i ∈ reach (tandem j) m) (hn : m+n ≤ L) :
    Local (reach (tandem j) (L+1)) (fun v => tangent j v n) i := by
  induction n using Nat.twoStepInduction generalizing m i with
  | zero => exact start 0 h (by omega)
  | one => exact start 1 h (by omega)
  | more n a b =>
    simp only [tangent]
    exact stepSum _ (a h (by omega)) (b h (by omega)) (fun d => b (neighbor h d) (by omega))


open LightDeflection.OpticalReflection (screen)
open LightDeflection.PulseBalance (lever agg)

def field (j : CubicSite) (v : Profile) : Modes.Field :=
  fun n i => side j n i v

def read (p : Sample) (j : CubicSite) (v : Profile) :=
  agg p (fun i d => lever p i d *
    OpticalReflection.transfer (PulseBalance.control p) (field j v) p.x.N i d)

def domain (j : CubicSite) (N : ℕ) := reach (tandem j) (2*N+3+1)
def coeff (p : Sample) (j l : CubicSite) := read p j (point l)

theorem data (p : Sample) (j : CubicSite) (s : p.x.j = setup j) (b : p.x.b = lateral j) :
    read p j c19SliceKernel = Passage.beam p := by
  have a : field j c19SliceKernel = OpticalReflection.asymmetric p.x := by
    have t : OpticalReflection.asymmetric p.x = fun n i => PulseInteractions.dy j n i :=
      PulseFlyby.tandemFields (PulseFlyby.route p) j p.x.N s b
    rw [t]
    funext n i
    exact (PulseSource.sidePhysical j n i).trans (PulseInteractions.actual j i n)
  rw [read,a,PulseBalance.opticalSum]

theorem diagonalSum (N n : ℕ) (hn : n ≤ N) {i l : CubicSite}
    (hi : i ∈ reach (tandem j) (N+2)) (hl : l ∈ reach (tandem j) (N+2))
    (u : Modes.Field) :
    R (domain j N) (fun v => OpticalReflection.link u (field j v) n i l) := by
  have q {k : CubicSite} (h : k ∈ reach (tandem j) (N+2)) (t : ℕ) (ht : t ≤ N+1) :
      C (domain j N) (fun v => field j v t k) :=
    (((propagate t h (by omega : N+2+t ≤ 2*N+3) 0).1).sub
      ((propagate t (inMirror h) (by omega : N+2+t ≤ 2*N+3) 0).1)).div 2
  exact (((((q hl (n+1) (by omega)).sub (q hi n (by omega))).dot _).scale 2).sub
    ((((q hl n (by omega)).sub (q hi (n+1) (by omega))).dot _).scale 2)).div 4

theorem expand (p : Sample) (j : CubicSite) (s : p.x.j = setup j) :
    R (domain j p.x.N) (read p j) := by
  unfold read agg
  apply R.sum
  intro i hi
  change i ∈ reach p.x.j.A (p.x.N+1) at hi
  rw [s] at hi
  change i ∈ reach (tandem j) (p.x.N+1) at hi
  apply R.sum
  intro d _
  apply R.scale
  unfold OpticalReflection.transfer
  apply R.sum
  intro k hk
  have l := Finset.mem_range.mp hk
  have h := diagonalSum p.x.N (j:=j) (i:=i) (l:=nb i d)
  have a := reachMono (tandem j) (show p.x.N+1 ≤ p.x.N+2 by omega) hi
  have b := neighbor hi d
  exact ((h k (by omega) a b _).add (h (k+1) (by omega) a b _)).scale _


theorem antisymmetric (p : Sample) (j l : CubicSite) :
    coeff p j (mirror (lateral j) l) = -coeff p j l := by
  have e : field j (point (mirror (lateral j) l)) = -field j (point l) := by
    have h : point (mirror (lateral j) l) = point l ∘ mirror (lateral j) := by
      funext i
      have a : mirror (lateral j) l = i ↔ l = mirror (lateral j) i :=
        (show Function.Involutive (mirror (lateral j)) from twice _).eq_iff
      simp [point,a]
    rw [h]
    funext n i
    exact PulseSource.swap _ _ _ _
  have m (u v : Modes.Field) (n : ℕ) (i k : CubicSite) :
      OpticalReflection.link u (-v) n i k = -OpticalReflection.link u v n i k := by
    simp [OpticalReflection.link,dotR,Complex.mul_re]; ring
  simp only [coeff,read,e,agg,OpticalReflection.transfer,m,← neg_add,mul_neg,Finset.sum_neg_distrib]

def left (p : Sample) (j : CubicSite) :=
  (domain j p.x.N).filter (fun l => lateral l < lateral j)

theorem fold (p : Sample) (j : CubicSite) (w : Profile) :
    (∑ i ∈ domain j p.x.N, w i * coeff p j i) =
      ∑ i ∈ left p j, (w i - w (mirror (lateral j) i)) * coeff p j i := by
  let b := lateral j
  let lower (i : CubicSite) := if lateral i < b then w i * coeff p j i else 0
  let upper (i : CubicSite) := if b < lateral i then w i * coeff p j i else 0
  have a : (∑ i ∈ domain j p.x.N, w i * coeff p j i) = (∑ i ∈ domain j p.x.N, lower i) +
      ∑ i ∈ domain j p.x.N, upper i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold lower upper
    rcases lt_trichotomy (lateral i) b with h|h|h
    · simp [h,not_lt.mpr h.le]
    · have k := antisymmetric p j i
      rw [fixedMirror h] at k
      simp [h,show coeff p j i = 0 by linarith only [k]]
    · simp [h,not_lt.mpr h.le]
  have u : (∑ i ∈ domain j p.x.N, upper i) = ∑ i ∈ domain j p.x.N, upper (mirror b i) := by
    have sym : Dynamic.reflected b (domain j p.x.N) = domain j p.x.N :=
      OpticalReflection.screenSym (PulseTail.tandemShot j (2*p.x.N+3))
    conv_lhs => arg 1; rw [← sym]
    rw [Dynamic.reflected,Finset.sum_image (Function.Involutive.injective (twice _)).injOn]
  rw [a,u,← Finset.sum_add_distrib,left,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  have e : b < lateral (mirror b i) ↔ lateral i < b := by simp [lateral,mirror];omega
  simp only [lower,upper,e,b,antisymmetric]
  split <;> ring


/-- Exact source expansion of the full signed measurement at any cutoff.
    Each source is counted once, on the side facing the origin. -/
theorem kernel (p : Sample) (j : CubicSite) (s : p.x.j = setup j) (c : p.x.b = lateral j) :
    Passage.beam p = ∑ i ∈ left p j, greenDiff (lateral j) i * coeff p j i := by
  have whole : Passage.beam p = ∑ i ∈ domain j p.x.N, c19SliceKernel i * coeff p j i :=
    (data p j s c).symm.trans (expand p j s)
  exact whole.trans (fold p j c19SliceKernel)

theorem positive (p : Sample) (j : CubicSite) (c : p.x.b = lateral j) {i} (h : i ∈ left p j) :
    0 < greenDiff (lateral j) i :=
  sub_pos.mpr (greenOrder (c ▸ p.positiveImpact) i (Finset.mem_filter.mp h).2)

def scale : ℝ := 1/(4*Real.pi)
def radius (i : CubicSite) := 1 + latticeRadius i
def error (i : CubicSite) := radius i * c19SliceKernel i - scale
def contrast (b : ℤ) (i : CubicSite) :=
  scale * (1 / radius i - 1 / radius (mirror b i))

theorem radiusPos (i : CubicSite) : 0 < radius i :=
  add_pos_of_pos_of_nonneg one_pos (lattice_radius_nonnegative i)

theorem asymptotic : Tendsto error cofinite (𝓝 0) := by
  have a := (Stage2.kernel_decay.add c19_slice_kernel_asymptotic).sub_const scale
  simp only [zero_add,show 1 / (4 * Real.pi) = scale from rfl,sub_self] at a
  apply a.congr
  intro i
  simp [error,radius,add_mul]

theorem geometry (b : ℤ) (i : CubicSite) :
    contrast b i =
      scale * (latticeRadius (mirror b i) - latticeRadius i) /
        (radius i * radius (mirror b i)) := by
  have h := (radiusPos i).ne'
  have g := (radiusPos (mirror b i)).ne'
  rw [contrast]
  field_simp
  unfold radius
  ring

theorem split (b : ℤ) (i : CubicSite) :
    greenDiff b i = contrast b i + (error i / radius i -
      error (mirror b i) / radius (mirror b i)) := by
  have h := (radiusPos i).ne'
  have g := (radiusPos (mirror b i)).ne'
  unfold greenDiff contrast error
  field_simp
  ring

/-- A radius of 1+r keeps the origin finite. The exact correction below
    includes that site. No assumption about clearance from the source. -/
def weight (p : Sample) (j i : CubicSite) := coeff p j i / radius i
def load (p : Sample) (j : CubicSite) :=
  ∑ i ∈ domain j p.x.N, |weight p j i|
def main (p : Sample) (j : CubicSite) :=
  ∑ i ∈ left p j, contrast (lateral j) i * coeff p j i
def defect (p : Sample) (j : CubicSite) :=
  ∑ i ∈ domain j p.x.N, error i * weight p j i

theorem reference (p : Sample) (j : CubicSite) :
    main p j = ∑ i ∈ domain j p.x.N, scale * weight p j i := by
  have h := fold p j (fun i => scale / radius i)
  rw [main,← show (∑ i ∈ domain j p.x.N, scale / radius i * coeff p j i) =
    ∑ i ∈ left p j, contrast (lateral j) i * coeff p j i from by
      rw [h];simp [contrast,mul_sub,div_eq_mul_inv]]
  exact Finset.sum_congr rfl fun _ _ => by unfold weight;ring

theorem distanceLaw (p : Sample) (j : CubicSite) (s : p.x.j = setup j) (c : p.x.b = lateral j) :
    Passage.beam p = main p j + defect p j := by
  have whole : Passage.beam p = ∑ i ∈ domain j p.x.N, c19SliceKernel i * coeff p j i :=
    (data p j s c).symm.trans (expand p j s)
  rw [whole,reference,defect,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← add_mul,error,weight,add_sub_cancel]
  have h := (radiusPos i).ne'
  field_simp

def core (p : Sample) (j : CubicSite) (S : Patch) :=
  ∑ i ∈ S, if i ∈ domain j p.x.N then error i * weight p j i else 0

/-- Uniform in duration, launch position and detector placement. Retain
    the signed correction on a finite set, including all near-source sites. -/
theorem tight {ε : ℝ} (he : 0 < ε) :
    ∃ S : Patch, ∀ p j, |defect p j - core p j S| ≤ ε * load p j := by
  have h := Filter.eventually_cofinite.mp
    (asymptotic.eventually (Metric.ball_mem_nhds (0:ℝ) he))
  refine ⟨h.toFinset,?_⟩
  intro p j
  let S := h.toFinset
  let D := domain j p.x.N
  have u : core p j S =
      ∑ i ∈ D, if i ∈ S then error i * weight p j i else 0 := by
    rw [core,← Finset.sum_filter,← Finset.sum_filter]
    have e : S.filter (fun i => i ∈ D) = D.filter (fun i => i ∈ S) := by
      ext; simp [and_comm]
    rw [show S.filter (fun i => i ∈ domain j p.x.N) = D.filter (fun i => i ∈ S) from e]
  rw [u,defect,← Finset.sum_sub_distrib,load,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  split
  · rw [sub_self,abs_zero];exact mul_nonneg he.le (abs_nonneg _)
  · next hi =>
    have a : |error i| < ε := by
      by_contra z
      apply hi
      apply h.mem_toFinset.mpr
      simpa [Metric.mem_ball,Real.dist_eq] using z
    rw [sub_zero,abs_mul]
    exact mul_le_mul_of_nonneg_right a.le (abs_nonneg _)


def active (p : Sample) (j i : CubicSite) :=
  if i ∈ domain j p.x.N then weight p j i else 0

section Limits
variable {ι : Type} {F : Filter ι} {p : ι → Sample} {j : ι → CubicSite}

theorem vanishes {B : ℝ} (hb : 0 < B)
    (small : ∀ i, Tendsto (fun k => active (p k) (j k) i) F (𝓝 0))
    (bound : ∀ᶠ k in F, load (p k) (j k) ≤ B) :
    Tendsto (fun k => defect (p k) (j k)) F (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨S,close⟩ := tight (show 0 < ε / 2 / B by positivity)
  have e : Tendsto (fun k => core (p k) (j k) S) F (𝓝 0) := by
    have a (i : CubicSite) : Tendsto (fun k => if i ∈ domain (j k) (p k).x.N then
        error i * weight (p k) (j k) i else 0) F (𝓝 0) := by
      have d := (small i).const_mul (error i)
      rw [mul_zero] at d
      simpa only [active,mul_ite,mul_zero] using d
    simpa only [core,Finset.sum_const_zero] using
      tendsto_finsetSum S (fun i _ => a i)
  filter_upwards [bound,Metric.tendsto_nhds.mp e _ (half_pos he)] with k v u
  rw [Real.dist_eq,sub_zero] at u ⊢
  have r := (close (p k) (j k)).trans
    (mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ ε/2/B))
  rw [div_mul_cancel₀ _ hb.ne'] at r
  have z := abs_add_le (defect (p k) (j k) - core (p k) (j k) S) (core (p k) (j k) S)
  rw [sub_add_cancel] at z
  linarith only [z,r,u]

theorem transfer {B L : ℝ} (hb : 0 < B)
    (launch : ∀ᶠ k in F, (p k).x.j = setup (j k) ∧ (p k).x.b = lateral (j k))
    (small : ∀ i, Tendsto (fun k => active (p k) (j k) i) F (𝓝 0))
    (bound : ∀ᶠ k in F, load (p k) (j k) ≤ B) :
    Tendsto (fun k => Passage.beam (p k)) F (𝓝 L) ↔
    Tendsto (fun k => main (p k) (j k)) F (𝓝 L) := by
  have z := vanishes hb small bound
  constructor
  · intro u
    have d := u.sub z
    rw [sub_zero] at d
    apply d.congr'
    filter_upwards [launch] with k h
    simp only [distanceLaw _ _ h.1 h.2,add_sub_cancel_right]
  · intro u
    have d := u.add z
    rw [add_zero] at d
    apply d.congr'
    filter_upwards [launch] with k h
    exact (distanceLaw _ _ h.1 h.2).symm

def angle (s : Sample) (n : ℕ) :=
  Release.conversion n * PulseFlyby.turn (PulseFlyby.route s) s.x.N

theorem measured (s : Sample) {n : ℕ} (a : Ranging.Aligned s n) :
    s.impact * angle s n = (1/Real.sqrt 2) * Passage.beam s := by
  have h := Passage.opticalLaw s a 0
  rw [PulseFlyby.measuredSample] at h
  rw [angle,mul_left_comm,h]

theorem signedDistance {n : ι → ℕ} {L : ℝ}
    (a : ∀ᶠ k in F, Ranging.Aligned (p k) (n k))
    (h : Tendsto (fun k => Passage.beam (p k)) F (𝓝 L)) :
    Tendsto (fun k => (p k).impact * angle (p k) (n k)) F (𝓝 ((1/Real.sqrt 2)*L)) := by
  apply (h.const_mul _).congr'
  filter_upwards [a] with k hk
  exact (measured _ hk).symm

theorem sustained {L : ℝ} (pos : 0 < L)
    (h : Tendsto (fun k => Passage.beam (p k)) F (𝓝 L)) :
    ∀ᶠ k in F, ∀ᶠ s in 𝓝[>] (0:ℝ),
      (∀ t, PulseFlyby.onPath (PulseFlyby.route (p k)) t →
        0 < Carrier.net (p k).x.j s (p k).x.N t mass) ∧
      0 < Joint.inward (p k).x (p k).incoming (p k).outgoing s := by
  filter_upwards [h.eventually (lt_mem_nhds pos)] with k hk
  have v : 0 < PulseFlyby.turn (PulseFlyby.route (p k)) (p k).x.N :=
    pos_of_mul_pos_right hk (by exact_mod_cast (p k).positiveImpact.le : (0:ℝ) ≤ ((p k).x.b:ℝ))
  exact PulseFlyby.physical (PulseFlyby.sampleReady (p k)) v
end Limits

/-- Normalized lateral first absolute moment of the *source response*
    coefficients, not a prescribed width of the incident beam. -/
def armRatio (b : ℤ) (i : CubicSite) := |1 - (lateral i:ℝ) / b|

def width (p : Sample) (j : CubicSite) :=
  ∑ i ∈ domain j p.x.N, armRatio (lateral j) i * |weight p j i|

theorem normSq (i : CubicSite) :
    latticeRadius i ^ 2 = (i 0:ℝ)^2+(i 1:ℝ)^2+(i 2:ℝ)^2 := by
  unfold latticeRadius
  rw [PiLp.norm_eq_of_L2,Fin.sum_univ_three]
  simp only [Real.norm_eq_abs,sq_abs]
  simpa using Real.sq_sqrt (show 0 ≤ (i 0:ℝ)^2+(i 1:ℝ)^2+(i 2:ℝ)^2 by positivity)

theorem radialArm {b : ℤ} (hb : 0 < b) (i : CubicSite) (hi : lateral i < b) :
    0 < contrast b i ∧ contrast b i ≤ (2*scale) * armRatio b i / radius i := by
  have bp : (0:ℝ) < b := by exact_mod_cast hb
  have ip : (lateral i:ℝ) < b := by exact_mod_cast hi
  have sp : 0 < scale := by unfold scale; positivity
  have r := lattice_radius_nonnegative i
  have t := lattice_radius_nonnegative (mirror b i)
  have a := radiusPos i
  have u := radiusPos (mirror b i)
  have diff : latticeRadius (mirror b i)^2 - latticeRadius i^2 =
      2*(b:ℝ)*((b:ℝ)-lateral i) := by
    rw [normSq,normSq];simp [mirror,lateral]; ring
  have inc : latticeRadius i < latticeRadius (mirror b i) := by
    nlinarith only [r,t,diff,mul_pos bp (sub_pos.mpr ip)]
  have step : (latticeRadius (mirror b i) - latticeRadius i)^2 ≤
      2*((b:ℝ)-lateral i)^2 := by
    have e : latticeRadius (mirror b i - i)^2 = 2*((b:ℝ)-lateral i)^2 := by
      rw [normSq];simp [mirror,lateral];ring
    rw [← e]
    apply pow_le_pow_left₀ (sub_nonneg.mpr inc.le)
    linarith only [lattice_radius_sub_add (mirror b i) i]
  have sep : (b:ℝ)^2 ≤ 2 * radius (mirror b i)^2 := by
    have l : (lateral (mirror b i):ℝ) = 2*(b:ℝ)-lateral i := by simp [mirror,lateral];ring
    have k : (lateral (mirror b i):ℝ)^2 ≤ 2*latticeRadius (mirror b i)^2 := by
      generalize mirror b i = x
      rw [normSq];simp only [lateral,Int.cast_sub]
      nlinarith [sq_nonneg ((x 1:ℝ)+x 2),sq_nonneg (x 0:ℝ)]
    have v : (b:ℝ)^2 ≤ (lateral (mirror b i):ℝ)^2 :=
      pow_le_pow_left₀ bp.le (by linarith only [ip,l]) _
    unfold radius
    nlinarith only [t,k,v]
  have w : (latticeRadius (mirror b i) - latticeRadius i) * (b:ℝ) ≤
      2*((b:ℝ)-lateral i)*radius (mirror b i) := by
    have y := mul_le_mul step sep (sq_nonneg _) (by positivity)
    have d := sub_pos.mpr ip
    nlinarith only [y,mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) d.le) u.le]
  rw [geometry]
  constructor
  · exact div_pos (mul_pos sp (sub_pos.mpr inc)) (mul_pos a u)
  · rw [armRatio,show 1 - (lateral i:ℝ) / b = ((b:ℝ)-lateral i)/b by rw [sub_div,div_self bp.ne'],abs_of_pos (div_pos (sub_pos.mpr ip) bp)]
    field_simp
    linarith only [w]

theorem widthBound (p : Sample) (j : CubicSite) (hb : 0 < lateral j) :
    |main p j| ≤ (2*scale) * width p j := by
  have hp : 0 < scale := by unfold scale; positivity
  rw [main,width,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b:=∑ i ∈ left p j, 2 * scale *
      (armRatio (lateral j) i * |weight p j i|)) (Finset.sum_le_sum ?_) ?_
  · intro i h
    obtain ⟨t,u⟩ := radialArm hb i (Finset.mem_filter.mp h).2
    rw [abs_mul,abs_of_pos t,weight,abs_div,abs_of_pos (radiusPos i)]
    exact (mul_le_mul_of_nonneg_right u (abs_nonneg (coeff p j i))).trans_eq (by ring)
  · apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro i _ _
    unfold armRatio
    positivity

/-- A nonzero inverse-impact coefficient cannot arise from a bounded
    response whose relative lateral moment vanishes. This concerns the
    sensitivity to the source, not the support of the initial pulse. -/
theorem narrow {ι : Type} {F : Filter ι} {p : ι → Sample} {j : ι → CubicSite}
    {B : ℝ} (hb : 0 < B)
    (launch : ∀ᶠ k in F, (p k).x.j = setup (j k) ∧ (p k).x.b = lateral (j k))
    (far : Tendsto (fun k => (lateral (j k):ℝ)) F atTop)
    (bound : ∀ᶠ k in F, load (p k) (j k) ≤ B)
    (thin : Tendsto (fun k => width (p k) (j k)) F (𝓝 0)) :
    Tendsto (fun k => Passage.beam (p k)) F (𝓝 0) := by
  have small (i) : Tendsto (fun k => active (p k) (j k) i) F (𝓝 0) := by
    have v : Tendsto (fun k => armRatio (lateral (j k)) i) F (𝓝 1) := by
      have y := (tendsto_const_nhds (x:=(lateral i:ℝ))).div_atTop far
      have w := (y.const_sub 1).abs
      rw [sub_zero,abs_one] at w
      exact w
    have u := thin.div v one_ne_zero
    rw [zero_div] at u
    apply squeeze_zero_norm' _ u
    filter_upwards [v.eventually (lt_mem_nhds zero_lt_one)] with k hk
    rw [Real.norm_eq_abs,Pi.div_apply,le_div_iff₀ hk,mul_comm]
    have nn (l) : 0 ≤ armRatio (lateral (j k)) l * |weight (p k) (j k) l| :=
      mul_nonneg (abs_nonneg _) (abs_nonneg _)
    unfold active width
    split
    · next h => exact Finset.single_le_sum (fun i _ => nn i) h
    · rw [abs_zero,mul_zero]
      exact Finset.sum_nonneg fun i _ => nn i
  apply (transfer hb launch small bound).mpr
  have z := thin.const_mul (2*scale)
  rw [mul_zero] at z
  apply squeeze_zero_norm' _ z
  filter_upwards [launch] with k h
  rw [Real.norm_eq_abs]
  exact widthBound _ _ (h.2 ▸ (p k).positiveImpact)

/-- Signed enclosure in measured units. One finite core suffices for
    every observation window at the chosen precision. -/
theorem enclosure {ε : ℝ} (e : 0 < ε) :
    ∃ S : Patch, ∀ (p : Sample) (j : CubicSite) (n : ℕ), p.x.j = setup j →
      p.x.b = lateral j → Ranging.Aligned p n →
      |angle p n - (main p j + core p j S) / (Real.sqrt 2 * p.impact)| ≤
        ε * load p j / (Real.sqrt 2 * p.impact) := by
  obtain ⟨S,h⟩ := tight e
  refine ⟨S,?_⟩
  intro p j n s b a
  have z := p.impactPos
  have u : angle p n = (main p j + defect p j) / (Real.sqrt 2 * p.impact) := by
    rw [← distanceLaw p j s b,eq_div_iff (by positivity),mul_comm _ (Real.sqrt 2 * p.impact),
      mul_assoc,measured p a]
    field_simp
  rw [u,← sub_div,add_sub_add_left_eq_sub,abs_div,
    abs_of_pos (by positivity : 0 < Real.sqrt 2 * p.impact)]
  exact div_le_div_of_nonneg_right (h p j) (by positivity)

/-- Quantitative version with no family, clearance or decay hypotheses.
    The constants depend only on the source kernel and tolerance. -/
theorem uniform {ε : ℝ} (e : 0 < ε) :
    ∃ K C : ℝ, 0 < C ∧ ∀ (p : Sample) (j : CubicSite), p.x.j = setup j →
      p.x.b = lateral j → K < (lateral j:ℝ) →
      |Passage.beam p| ≤ ε * load p j + C * width p j := by
  obtain ⟨S,h⟩ := tight e
  let M := ∑ i ∈ S, |error i|
  let K := ∑ i ∈ S, 2*|(lateral i:ℝ)|
  have mn : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have sp : 0 < scale := by unfold scale; positivity
  refine ⟨K,2*scale + 2*M,by positivity,?_⟩
  intro p j s b g
  have hj : 0 < lateral j := b ▸ p.positiveImpact
  have u : (0:ℝ) < lateral j := by exact_mod_cast hj
  have q (i) (hi : i ∈ S) : 1/2 ≤ armRatio (lateral j) i := by
    have l : 2*|(lateral i:ℝ)| ≤ K := by
      unfold K
      exact Finset.single_le_sum (fun k _ => show (0:ℝ) ≤ 2*|(lateral k:ℝ)| by positivity) hi
    have r : (lateral i:ℝ)/lateral j ≤ 1/2 := by
      rw [div_le_iff₀ u]
      linarith [le_abs_self (lateral i:ℝ)]
    exact le_trans (by linarith : (1:ℝ)/2 ≤ 1 - (lateral i:ℝ)/lateral j) (le_abs_self _)
  have v : |core p j S| ≤ 2*M*width p j := by
    have eq : core p j S = ∑ i ∈ domain j p.x.N,
        if i ∈ S then error i * weight p j i else 0 := by
      rw [core,← Finset.sum_filter,← Finset.sum_filter]
      have a : S.filter (fun i => i ∈ domain j p.x.N) =
          (domain j p.x.N).filter (fun i => i ∈ S) := by ext; simp [and_comm]
      rw [a]
    rw [eq,width,Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    split
    · next hi =>
      have t : |error i| ≤ M := by
        unfold M
        exact Finset.single_le_sum (fun k _ => abs_nonneg (error k)) hi
      rw [abs_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [t,mn,q i hi]) (abs_nonneg _)
    · rw [abs_zero]; unfold armRatio; positivity
  rw [distanceLaw p j s b]
  have t := abs_add_le (defect p j - core p j S) (core p j S)
  rw [sub_add_cancel] at t
  exact (abs_add_le _ _).trans (by linarith only [widthBound p j hj,h p j,v,t])

end LightDeflection.PulseDistance
