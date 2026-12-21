import LightDeflection.CloudTest
import LightDeflection.BodyExtension
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

/-- A real shift along the current matter vector leaves phase charge fixed.
The axial chi adjustment is selected to give equal initial phase charges. -/
def dose (i : CubicSite) (s : ℝ) := pop s i * pitch i s
def supplement (i : CubicSite) (s : ℝ) :=
  dose i s / (rad s i * LeanMetric.alpha.im)

def offsetP (i : CubicSite) (s x : ℝ) :=
  (Real.sqrt (pop s i):ℂ) - ↑(2*pitch i s*x) * (history s 1).psi i 2

def priorPair (A : Patch) (x : Shape) (a s : ℝ) : Q :=
  let b := history s 0
  ⟨fun i => if i ∈ A then ![0,0,b.psi i 2 + offsetP i s (x i)] else b.psi i,
   fun i => if i ∈ A then ![-(a:ℂ),0,b.chi i 2 -
     LeanMetric.alpha^2 * (supplement i s:ℂ)] else b.chi i⟩

def launchPair (A : Patch) (x : Shape) (a s : ℝ) :=
  evolve (1/19) (priorPair A x a s) (history s 1)

variable (A : Patch) (x : Shape) (a : ℝ) {s : ℝ}

theorem pairDressed (h : Bath (history s)) :
    Dressed (launchPair A x a s) (history s) A := by
  refine ⟨free _ _ _,h.free,h.axis,?_⟩
  intro i hi
  simp [same,launchPair,evolve,priorPair,hi]

theorem followPair (h : Bath (history s)) (i : CubicSite) :
    let q := launchPair A x a s 2
    let b := history s 2
    q.psi i = ![0,0,b.psi i 2 - (if i ∈ A then offsetP i s (x i) else 0)] ∧
    q.chi i = ![if i ∈ A then (a:ℂ) else 0,0,
      LeanMetric.alpha^2 * ↑(rad s i + (if i ∈ A then supplement i s else 0))] := by
  have eq := clockMatch 2 i s
  intro q b
  have p (k : Fin 3) : q.psi i k = b.psi i k + (history s 0).psi i k -
      (priorPair A x a s).psi i k := by
    unfold q b
    rw [show history s 2 = _ from forced h.free 0]
    simp [launchPair,evolve,advance,advanceRow,Wave.tick,ApprovedLight.step]
    ring
  have c (k : Fin 3) : q.chi i k = b.chi i k + (history s 0).chi i k -
      (priorPair A x a s).chi i k := by
    unfold q b
    rw [show history s 2 = _ from forced h.free 0]
    simp [launchPair,evolve,advance,advanceRow,Wave.tick,ApprovedLight.step]
    ring
  change b.chi i 2 = LeanMetric.alpha^2 * (rad s i:ℂ) at eq
  have ab : axial b i := h.axis 2 i
  have u := h.axis 0 i
  constructor
  · funext k
    rw [p]
    fin_cases k <;> by_cases m : i ∈ A <;>
      simp [priorPair,m,ab.2.2.1,ab.2.2.2,u.2.2.1,u.2.2.2]
    ring
  · funext k
    rw [c]
    fin_cases k <;> by_cases m : i ∈ A <;>
      simp [priorPair,m,ab.1,ab.2.1,u.1,u.2.1,eq]
    ring

theorem bathMatter (i : CubicSite) (n : ℕ) :
    ∀ᶠ s : ℝ in 𝓝 0, (history s n).psi i 2 =
      tuned i s ^ n * ↑(Real.sqrt (pop s i)) := by
  filter_upwards [rotorMatch i] with s h
  change V2.clockAmplitude (pop s i) (1/19) (load i s) n * haloDirection 2 = _
  simp only [V2.clockAmplitude,h]
  simp [haloDirection,basis,tuned]

theorem popPositive (i : CubicSite) : ∀ᶠ s : ℝ in 𝓝 0, 0 < pop s i := by
  filter_upwards [environment] with s h
  rw [← (h.2 1 i).2]
  exact sq_pos_of_pos (norm_pos_iff.mpr (h.1.present 1 i))

end LightDeflection.Matter
