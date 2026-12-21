import LightDeflection.PairForce
import LightDeflection.PairWindow
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (L : Window) (j : CubicSite) (N : ℕ) (t : ℤ)

def cover (j : CubicSite) (N : ℕ) :=
  let A := reach (tandem j) (N+5)
  A ∪ reflected (lateral j) A

theorem coverSym : reflected (lateral j) (cover j N) = cover j N := by
  simp [cover,reflected,Finset.image_union,Finset.image_image,Function.comp_def,twice,
    Finset.union_comm]

/-- Three extra time layers are needed by the selector. -/
theorem offWindow (s : ℝ) {i : CubicSite} (hi : i ∉ cover j N) (d : C19Neighbor) :
    accumulated (L.read (launchField j s)) N i d = 0 := by
  have a : i ∉ reach (tandem j) (N+5) := fun h => hi (Finset.mem_union_left _ h)
  rw [reach] at a
  have silent (l : CubicSite) (hl : l ∉ reach (tandem j) (N+4)) (m : ℕ) (hm : m ≤ N+4) :
      launchField j s m l = 0 := (Carrier.silent (setup j) s hl m hm).1
  have z (l : CubicSite) (hl : l ∉ reach (tandem j) (N+4)) (m : ℕ) (hm : m ≤ N+1) :
      L.read (launchField j s) m l = 0 := by
    simp only [Window.read,silent l hl m (by omega),silent l hl (m+1) (by omega),
      silent l hl (m+2) (by omega),silent l hl (m+3) (by omega),mul_zero,add_zero]
  apply Finset.sum_eq_zero
  intro n hn
  have h := Finset.mem_range.mp hn
  have x := z i (smaller a)
  have y := z _ (around a d)
  simp [x n (by omega),x (n+1) (by omega),x (n+2) (by omega),
    y n (by omega),y (n+1) (by omega),y (n+2) (by omega),Carrier.flux,dotR]

def collected (w : Bond) (s : ℝ) :=
  plane (cover j N) t w (accumulated (L.read (launchField j s)) N)

def contrast (s : ℝ) :=
  mixed (cover j N) (lateral j) N t
    (evenPart (lateral j) (L.read (launchField j s)))
    (L.read (twiceSummed (oddPart (lateral j) (increment j s))))

theorem fromForces :
    contrast L j N t = collected L j N t (offset (lateral j)) := by
  funext s
  unfold contrast
  rw [← oddHistory,← readOdd,← lateralResponse (coverSym j N)]
  rfl

theorem zeroContrast : contrast L j N t 0 = 0 := by
  have e (n) : lit (setup j) 0 n = viewed (lateral j) (lit (setup j) 0 n) := by
    simpa only [lit,setup,pair,tandemSymmetry] using
      packetMirror exampleLaunch (Real.pi/3) (tandem j) (depth j)
        (b:=lateral j) (s:=0) (Or.inr rfl) n
  have h (n i) : launchField j 0 n i = launchField j 0 n (mirror (lateral j) i) :=
    congrArg (fun y : Q => y.chi i 0) (e n)
  rw [fromForces]
  apply parityZero (coverSym j N) N t (f:=L.read (launchField j 0))
  left
  funext n i
  simp only [reflectedField,Window.read,← h n i,← h (n+1) i,← h (n+2) i,← h (n+3) i]

theorem smoothRead (n : ℕ) (i : CubicSite) :
    DifferentiableAt ℝ (fun s => L.read (launchField j s) n i) 0 := by
  have h (m) : DifferentiableAt ℝ (fun s => launchField j s m i) 0 :=
    (packetSmooth exampleLaunch (Real.pi/3) (tandem j) (depth j) m).1 i 0
  unfold Window.read
  fun_prop

set_option maxHeartbeats 800000 in
theorem smoothCollected (w : Bond) :
    DifferentiableAt ℝ (collected L j N t w) 0 := by
  unfold collected plane
  apply DifferentiableAt.fun_sum
  intro i _
  apply DifferentiableAt.fun_sum
  intro d _
  by_cases h : t ≤ depth i ∧ depth (nb i d) < t
  · simp only [h]
    apply DifferentiableAt.const_mul
    unfold accumulated
    apply DifferentiableAt.fun_sum
    intro n _
    have u := smoothRead L j
    unfold Carrier.flux dotR
    simp only [Complex.normSq_apply,Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im]
    fun_prop
  · simp only [h]
    exact differentiableAt_const _

def reading : Aperture.Reading where
  flux := collected L j N t mass
  moment := contrast L j N t
  rate := deriv (contrast L j N t) 0
  powerLimit := Aperture.rightContinuous (Aperture.fromSmooth (smoothCollected L j N t mass))
  zero := zeroContrast L j N t
  linear := Aperture.fromSmooth (by rw [fromForces]; exact smoothCollected L j N t _)

theorem pairedInward (p : 0 < collected L j N 2 mass 0)
    (q : 0 < collected L j N 4 mass 0)
    (sign : deriv (contrast L j N 4) 0 * collected L j N 2 mass 0 <
      deriv (contrast L j N 2) 0 * collected L j N 4 mass 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < collected L j N 2 mass s ∧ 0 < collected L j N 4 mass s ∧
      (reading L j N 2).secant (reading L j N 4) 2 s < 0 :=
  Aperture.Reading.inward (reading L j N 2) (reading L j N 4) 2 p q (by norm_num) sign


/-- Positive means inward. Both powers and both moments vary with cutoff.
At fixed strength the signed increments retain their cancellations. -/
def advantage (s : ℝ) :=
  contrast L j N 2 s * collected L j N 4 mass s -
  contrast L j N 4 s * collected L j N 2 mass s

theorem signAt {s : ℝ} (p : 0 < collected L j N 2 mass s)
    (q : 0 < collected L j N 4 mass s) :
    (reading L j N 2).secant (reading L j N 4) 2 s < 0 ↔ 0 < advantage L j N s := by
  simp only [Aperture.Reading.secant,Aperture.Reading.centerAt,reading,advantage]
  rw [div_lt_iff₀ (by norm_num : (0:ℝ)<2),zero_mul,sub_neg,div_lt_div_iff₀ q p,sub_pos]

/-- An exact all-later-cutoff criterion at ONE fixed source strength. -/
theorem sustainedIff (s : ℝ)
    (power : ∀ m, 0 < collected L j (N+m) 2 mass s ∧ 0 < collected L j (N+m) 4 mass s) :
    (∀ m, (reading L j (N+m) 2).secant (reading L j (N+m) 4) 2 s < 0) ↔
    ∀ m, (∑ k ∈ Finset.range m,
        (advantage L j (N+k) s - advantage L j (N+k+1) s)) < advantage L j N s := by
  apply forall_congr'
  intro m
  rw [signAt L j _ (power m).1 (power m).2]
  have h := Finset.sum_range_sub (fun k => advantage L j (N+k) s) m
  simp only [Nat.add_zero] at h
  simp only [Nat.add_assoc]
  have eq : (∑ k ∈ Finset.range m, (advantage L j (N+k) s -
      advantage L j (N+(k+1)) s)) = advantage L j N s - advantage L j (N+m) s := by
    simpa only [← Finset.sum_neg_distrib, neg_sub] using congrArg Neg.neg h
  rw [eq,sub_lt_self_iff]

end LightDeflection.Dynamic.Flyby.Modes
