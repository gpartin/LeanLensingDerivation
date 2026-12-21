import LightDeflection.PushGravity
import LightDeflection.PushTrace
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

/-- Rotate the transverse chi input only. This leaves the starting
axial charges and the entire middle layer unchanged. -/
def spinPrior (A : Patch) (a s : ℝ) (z : CubicSite → ℂ) : Q :=
  let y := priorPair A (fun _ => 0) a s
  ⟨y.psi,fun k => if k ∈ A then ![-(a:ℂ)*z k,0,y.chi k 2] else y.chi k⟩

def spinTrial (A : Patch) (a s : ℝ) (z : CubicSite → ℂ) :=
  evolve (1/19) (spinPrior A a s z) (history s 1)

def align (s : ℝ) (k : CubicSite) := spin * star (tuned k s)

variable (A : Patch) (a : ℝ) {s : ℝ} (z : CubicSite → ℂ)

theorem sameStart (h : Bath (history s)) :
    Dressed (spinTrial A a s z) (history s) A ∧
    ∀ i, excess (spinTrial A a s z) (history s) 0 i =
        excess (launchPair A (fun _ => 0) a s) (history s) 0 i ∧
      cloudExcess (spinTrial A a s z) (history s) 0 i =
        cloudExcess (launchPair A (fun _ => 0) a s) (history s) 0 i := by
  refine ⟨⟨free _ _ _,h.free,h.axis,?_⟩,?_⟩
  · intro i hi
    simp [same,spinTrial,spinPrior,evolve,priorPair,hi]
  · intro i
    refine ⟨rfl,?_⟩
    by_cases hi : i ∈ A <;>
      simp [cloudExcess,regulatorQ,torque,spinTrial,spinPrior,evolve,launchPair,hi,
        Fin.sum_univ_succ,(h.axis 1 i).1,(h.axis 1 i).2.1]

theorem rotatedW (h : Bath (history s)) (i : CubicSite) (k : Fin 3) :
    W (spinTrial A a s z 2) i k =
      z i * W (launchPair A (fun _ => 0) a s 2) i k := by
  let r := spinTrial A a s z
  let q := launchPair A (fun _ => 0) a s
  have e : (r 2).psi = (q 2).psi := rfl
  have t (l : Fin 3) : (r 2).chi i l = (q 2).chi i l +
      (q 0).chi i l - (r 0).chi i l := by
    simp [r,q,spinTrial,launchPair,evolve,advance,advanceRow]
    ring
  have p := (followPair A (fun _ => 0) a h i).1
  have c := (followPair A (fun _ => 0) a h i).2
  change (q 2).psi i = _ at p
  change (q 2).chi i = _ at c
  have f : (r 2).chi i 0 = z i * (q 2).chi i 0 := by
    rw [t]
    rw [c]
    change _ + (priorPair A (fun _ => 0) a s).chi i 0 - (spinPrior A a s z).chi i 0 = _
    by_cases hi : i ∈ A <;> simp [spinPrior,priorPair,hi]; ring
  have g : (r 2).chi i 1 = 0 := by
    rw [t]
    rw [c]
    change _ + (priorPair A (fun _ => 0) a s).chi i 1 - (spinPrior A a s z).chi i 1 = _
    by_cases hi : i ∈ A <;> simp [spinPrior,priorPair,hi]
  change W (r 2) i k = z i * W (q 2) i k
  fin_cases k <;> simp [W,wedge,e,p,f,g,c]; ring_nf

end LightDeflection.Matter
