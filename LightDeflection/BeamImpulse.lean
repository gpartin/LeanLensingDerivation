import LightDeflection.PairPassage
import LightDeflection.MirrorKicks
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Unscaled direct C19 spring commutes with reflection of a scalar field. -/
theorem springOdd (b : ℤ) (f : Field) (n : ℕ) (i : CubicSite) :
    (bonds i (f n) - bonds (mirror b i) (f n))/2 = bonds i (oddPart b f n) := by
  unfold bonds
  rw [← Fintype.sum_equiv flipDir
    (fun d => (c19Weight (flipDir d):ℂ)*(f n (nb (mirror b i) (flipDir d))-f n (mirror b i)))
    (fun d => (c19Weight d:ℂ)*(f n (nb (mirror b i) d)-f n (mirror b i))) (fun _ => rfl)]
  rw [← Finset.sum_sub_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d _
  rw [keepWeight,← mirroredNeighbor]
  simp only [oddPart]
  ring

def restoring (x : Q) (i : CubicSite) : ℂ :=
  ((-(density (x.psi i) + 3*(density (x.chi i)-361)^5/19^8):ℝ):ℂ)
def areaTerm (x : Q) (i : CubicSite) : ℂ :=
  ((2/361:ℝ):ℂ) * adj (x.psi i) (lap (W x) i) 0

variable (j : CubicSite) (s : ℝ)

def gapField := oddPart (lateral j) (launchField j s)
def gapForce := oddPart (lateral j) (increment j s)

/-- The term multiplying the shared field can drive a difference even
when the local transverse gap vanishes. No division by the field. -/
theorem gapEquation (n : ℕ) (i : CubicSite) :
    let x := lit (setup j) s (n+1)
    let m := mirror (lateral j) i
    gapForce j s n i = (Wave.tick:ℂ)^2 *
      (2*bonds i (gapField j s (n+1)) +
        (restoring x i + restoring x m)/2 * gapField j s (n+1) i +
        (restoring x i - restoring x m)/2 * evenPart (lateral j) (launchField j s) (n+1) i +
        (areaTerm x i - areaTerm x m)/2) := by
  dsimp only
  unfold gapField
  rw [← springOdd]
  simp only [gapForce,oddPart,evenPart,increment,launchField,Carrier.amp,Carrier.forcing,
    onC,restoring,areaTerm]
  ring

theorem gapLaw (i : CubicSite) :
    Memory.Driven (fun n => gapField j s n i) (fun n => gapForce j s n i) := by
  intro n
  simp only [Memory.speed,gapField,gapForce,oddPart,nativeStep j s i n,
    nativeStep j s (mirror (lateral j) i) n]
  ring

theorem exactImpulse (i : CubicSite) (N : ℕ) :
    let g := fun n => gapForce j s n i
    gapField j s (N+1) i - gapField j s N i = Memory.impulse g N ∧
    gapField j s N i = (N:ℂ)*Memory.impulse g N - Memory.moment g N := by
  have h := Memory.memory (gapLaw j s i) N
  have a : gapField j s 0 i = 0 := initialParity j s i 0 (Or.inl rfl)
  have b : gapField j s 1 i = 0 := initialParity j s i 1 (Or.inr rfl)
  simp only [Memory.speed,a,b,sub_zero,zero_add] at h
  exact ⟨h.1,by rw [← h.1]; exact h.2⟩

/-- A complete local passage erases the net unweighted impulse,
even without absolute summability of the force. -/
theorem clearedImpulse (i : CubicSite)
    (h : Tendsto (fun n => gapField j s n i) atTop (𝓝 0)) :
    Tendsto (Memory.impulse (fun n => gapForce j s n i)) atTop (𝓝 0) :=
  (Memory.speedGone h).congr (fun n => (exactImpulse j s i n).1)

def raw : Window := ⟨1,0,0,0⟩

theorem rawRead (f : Field) : raw.read f = f := by
  funext n i
  simp [raw,Window.read]

theorem filteredLaw (L : Window) (i : CubicSite) :
    Memory.Driven (fun n => L.read (gapField j s) n i)
      (fun n => L.read (gapForce j s) n i) := by
  intro n
  have h (m : ℕ) := gapLaw j s i m
  simp only [Memory.speed] at h
  simp only [Memory.speed,Window.read,← h]
  ring

end LightDeflection.Dynamic.Flyby.Modes
