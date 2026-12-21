import LightDeflection.PulseMix
noncomputable section
namespace LightDeflection.Receiver
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic hiding ratio
open LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes hiding A B
open LightDeflection.PulseSpeed
open LightDeflection.MaxwellReuse
open LightDeflection.PulseComparison
set_option maxHeartbeats 1200000
open LightDeflection.EntranceTiming

/-- Subtract the populated restoring term from the on-site force.
This is an identity for the nonlinear update, with all bonds retained. -/
def residualKick (z u localForce links : ℂ) :=
  (2-(z+star z))*u + (Wave.tick:ℂ)^2 * (localForce + 2*links)

def chiDrive (x : Q) (i : CubicSite) :=
  residualKick alpha (x.chi i 0) (onC x i 0) (bonds i (fun j => pullC x i j 0))
def psiDrive (x : Q) (i : CubicSite) :=
  residualKick beta (x.psi i 0) (onP x i 0) (bonds i (fun j => pullP x i j 0))

def scoreAt (q : History) (i : CubicSite) (N : ℕ) :=
  pair alpha (fun k => chiDrive (q (k+1)) i) N +
  pair beta (fun k => psiDrive (q (k+1)) i) N

theorem drives {q : History} (freeQ : Stage1.FreelyEvolves Wave.tick q)
    {i : CubicSite} (z : axial (q 0) i) (o : axial (q 1) i) :
    driven alpha (fun k => (q k).chi i 0) (fun k => chiDrive (q (k+1)) i) ∧
    driven beta (fun k => (q k).psi i 0) (fun k => psiDrive (q (k+1)) i) := by
  refine ⟨⟨z.1,o.1,?_⟩,⟨z.2.2.1,o.2.2.1,?_⟩⟩
  · intro k
    dsimp only
    rw [forced freeQ]
    simp only [advance,advanceRow,(decompose (q (k+1)) i 0).1,chiDrive,residualKick]
    ring
  · intro k
    dsimp only
    rw [forced freeQ]
    simp only [advance,advanceRow,(decompose (q (k+1)) i 0).2,psiDrive,residualKick]
    ring

theorem signalBounds {q : History} (freeQ : Stage1.FreelyEvolves Wave.tick q)
    {i : CubicSite} (z : axial (q 0) i) (o : axial (q 1) i) (N : ℕ) :
    0.72 * size (q N) i ≤ scoreAt q i N ∧
    scoreAt q i N ≤ 2 * (size (q N) i + size (q (N+1)) i) := by
  obtain ⟨r,t⟩ := drives freeQ z o
  have a := comparison reference_rotors.1 alphaBounds.2.2.1 r N
  have b := comparison reference_rotors.2.1 (by linarith [betaBounds.2]) t N
  simp only [scoreAt,size]
  constructor
  · linarith only [a.1,b.1]
  · linarith only [a.2,b.2]

theorem outside (a : Launch) (e : ℝ) (F : Patch) (c : ℤ) {s : ℝ}
    (hb : Bath (Stage2.history s)) {i : CubicSite} (away : c < depth i) (N : ℕ) :
    let q := packet a e F c s
    0.72 * size (q N) i ≤ scoreAt q i N ∧
    scoreAt q i N ≤ 2 * (size (q N) i + size (q (N+1)) i) := by
  have z : axial (packet a e F c s 0) i := by
    simpa [Dynamic.axial,packet,cross,evolve,LightDeflection.Dynamic.join,not_le.mpr away] using gravityAxial s 0 i
  exact signalBounds (launched a e F c s) z (packetCone a e F c hb 0 i (by omega)) N

end LightDeflection.Receiver
