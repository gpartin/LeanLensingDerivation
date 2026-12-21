import LightDeflection.JointPhase
noncomputable section
namespace LightDeflection.Joint
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000
open LightDeflection.Dynamic.Flyby LightDeflection.Matter

/-- Local test of a putative identity valid for all freely evolving histories.
These data are not the point-source scattering experiment. -/
def uniform : Q :=
  ⟨fun _ => ![19+19*Complex.I,0,0],fun _ => ![19,0,0]⟩

def initial (t : ℝ) (i : CubicSite) : Q :=
  ⟨uniform.psi,fun j => ![if j = i then (t:ℂ) else 0,0,0]⟩

def trial (t : ℝ) (i : CubicSite) := evolve (1/19) (initial t i) uniform

theorem trialFree (t : ℝ) (i : CubicSite) :
    Stage1.FreelyEvolves (1/19) (trial t i) := free _ _ _

theorem trialStep (t : ℝ) (i j : CubicSite) :
    Carrier.amp (trial t i) 2 j = -Carrier.amp (trial t i) 0 j := by
  have a : lap uniform.chi j = c3Zero := by
    funext k
    simp [lap,scalarC19Laplacian,uniform,c3Zero]
  have b : lap (W uniform) j = c3Zero := by
    funext k
    simp [lap,scalarC19Laplacian,W,uniform,c3Zero]
  change (advance (1/19) (initial t i) uniform).chi j 0 = -(initial t i).chi j 0
  simp only [advance,advanceRow,a,b]
  norm_num [kickC,uniform,adj,c3ScaleReal,c3Add,c3Zero,density,
    Fin.sum_univ_succ,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

/-- Arbitrary first-order carrier flux at zero spatial phase and with
zero endpoint correction. Both signs occur in the exact update. -/
theorem phaseInsufficient (t : ℝ) (i : CubicSite) (d : C19Neighbor) (h : nb i d ≠ i) :
    let q := trial t i
    let f := fun n => Carrier.amp q n i
    let g := fun n => Carrier.amp q n (nb i d)
    phaseLink (f 1) (g 1) = 0 ∧ sideBand f g 1 = sideBand f g 0 ∧
    Carrier.flow q 0 i d = -19*c19Weight d*t := by
  have a (j) : Carrier.amp (trial t i) 1 j = 19 := rfl
  have b : Carrier.amp (trial t i) 0 i = (t:ℂ) := by simp [Carrier.amp,trial,evolve,initial]
  have c : Carrier.amp (trial t i) 0 (nb i d) = 0 := by simp [Carrier.amp,trial,evolve,initial,h]
  dsimp only
  norm_num [Carrier.flow,Carrier.flux,sideBand,gap,phaseLink,dotR,
    trialStep,a,b,c,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

end LightDeflection.Joint
