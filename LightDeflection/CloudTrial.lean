import LightDeflection.BodyCore
import LightDeflection.BodyCalibration
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

/-- A unit excess of matter charge. A transverse pair carries 19 t²
of it, leaving the remainder on the longitudinal component. -/
def splitSeed (j : CubicSite) (f : Shape) (t s : ℝ) : Q :=
  let x := history s 0
  let y := history s 1
  ⟨fun i => if i = j then
    ![-Complex.I * (t:ℂ),0,x.psi i 2 - Complex.I * ↑(((1/19:ℝ)-t^2)/pop s j) * y.psi i 2]
    else x.psi i, (dent x f).chi⟩

def splitNow (j : CubicSite) (g : Shape) (t s : ℝ) : Q :=
  let y := history s 1
  ⟨fun i => if i = j then ![(t:ℂ),0,y.psi i 2] else y.psi i, (dent y g).chi⟩

def trial (j : CubicSite) (f g : Shape) (t s : ℝ) :=
  evolve (1/19) (splitSeed j f t s) (splitNow j g t s)

def trialExcess (j : CubicSite) (f g : Shape) (t s : ℝ) (n : ℕ) (i : CubicSite) :=
  excess (trial j f g t s) (reference s f g) n i

variable (j : CubicSite) (f g : Shape) (t : ℝ) {s : ℝ}

theorem splitDressed (h : Bath (history s)) :
    Dressed (trial j f g t s) (reference s f g) {j} := by
  have a (n : ℕ) (u : Shape) (k : CubicSite) : axial (dent (history s n) u) k := by
    simp [axial,dent,(h.axis n k).2.2.1,(h.axis n k).2.2.2]
  refine ⟨free _ _ _,free _ _ _,axialForever (a 0 f) (a 1 g),?_⟩
  intro i hi
  have e : i ≠ j := by simpa using hi
  simp [trial,reference,evolve,same,splitSeed,splitNow,dent,e]

theorem splitDose (h : Bath (history s))
    (hp : ‖(history s 1).psi j 2‖^2 = pop s j) :
    trialExcess j f g t s 0 j = 1 := by
  have p : pop s j ≠ 0 := by
    rw [← hp]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (h.present 1 j))
  have v : Complex.normSq ((history s 1).psi j 2) = pop s j := by
    rw [Complex.normSq_eq_norm_sq,hp]
  simp [trialExcess,excess,trial,reference,evolve,charge,LeanGauge.Matter.charge,
    LeanGauge.Matter.cross,asState,splitSeed,splitNow,dent,Fin.sum_univ_succ,
    (h.axis 0 j).2.2.1,(h.axis 0 j).2.2.2,Complex.mul_im,Complex.mul_re,pow_two]
  rw [Complex.normSq_apply] at v
  field_simp
  linear_combination (1-19*t^2) * v

theorem splitAmount (h : Bath (history s))
    (hp : ‖(history s 1).psi j 2‖^2 = pop s j) :
    amount {j} (trial j f g t s) (reference s f g) = 1 := by
  simpa [amount,moment,trialExcess] using splitDose j f g t h hp

theorem axialTrial (h : Bath (history s)) (n : ℕ) (i : CubicSite) :
    axial (trial j f g 0 s n) i := by
  apply axialForever
  · intro l
    by_cases hl : l = j <;> simp [axial,splitSeed,dent,hl,(h.axis 0 l).2.2.1,(h.axis 0 l).2.2.2]
  · intro l
    by_cases hl : l = j <;> simp [axial,splitNow,dent,hl,(h.axis 1 l).2.2.1,(h.axis 1 l).2.2.2]

end LightDeflection.Matter
