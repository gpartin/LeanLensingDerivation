import LightDeflection.EmptyTransfer
import LightDeflection.BodyCalibration
noncomputable section
namespace LightDeflection.EmptyFar
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000

open LightDeflection.Matter LightDeflection.Dynamic.Flyby
/-- The disturbance occupies only A on the two initial layers.
Every site beyond A starts in the exact point solution. -/
def seeded (a : Launch) (e s : ℝ) (A : Patch) (n : ℕ) : Q :=
  ⟨(field s n).psi, fun i => if i ∈ A then (waveSeed a e s n (P s)).chi i
    else (field s n).chi i⟩

def finiteWave (a : Launch) (e : ℝ) (A : Patch) (s : ℝ) :=
  evolve Wave.tick (seeded a e s A 0) (seeded a e s A 1)

theorem finiteFree (a : Launch) (e : ℝ) (A : Patch) (s : ℝ) :
    Stage1.FreelyEvolves Wave.tick (finiteWave a e A s) := free _ _ _

theorem undisturbed (a : Launch) (e : ℝ) (A : Patch) (s : ℝ) (hs : Valid s)
    (n : ℕ) (i : CubicSite) (away : i ∉ reach A n) :
    same (finiteWave a e A s n) (field s n) i ∧
    same (finiteWave a e A s (n+1)) (field s (n+1)) i := by
  apply footprint (finiteFree a e A s) (exactMotion s hs) _ n i away
  intro j hj
  have h (k : ℕ) : same (seeded a e s A k) (field s k) j :=
    ⟨rfl,by simp [seeded,hj]⟩
  exact ⟨h 0,h 1⟩

theorem patchAgreement (a : Launch) (e s : ℝ) (A : Patch) (n : ℕ) (i : CubicSite)
    (h : safe A n i) :
    same (finiteWave a e A s n) (probe a e P s n) i ∧
    same (finiteWave a e A s (n+1)) (probe a e P s (n+1)) i := by
  induction n generalizing i with
  | zero =>
    have b (k : ℕ) : same (seeded a e s A k) (waveSeed a e s k (P s)) i :=
      ⟨rfl,by simp only [seeded,ite_eq_left h.1]⟩
    exact ⟨b 0,b 1⟩
  | succ n ih =>
    obtain ⟨x,y⟩ := ih i h.1
    exact ⟨y,locality Wave.tick x y (fun d => (ih _ (h.2 d)).2)⟩

theorem patchControl (a : Launch) (e : ℝ) (A : Patch) (n : ℕ) (i : CubicSite)
    (h : safe A n i) :
    same (finiteWave a e A 0 n) (beam a e n) i ∧
    same (finiteWave a e A 0 (n+1)) (beam a e (n+1)) i := by
  have b := patchAgreement a e 0 A n i h
  rwa [controlWave a e P (fun j => (emptyControl j).2)] at b

theorem patchFlow (a : Launch) (e : ℝ) (A : Patch) (n : ℕ) (i : CubicSite)
    (h : safe A (n+2) i) (d : C19Neighbor) :
    HasDerivAt (fun s => Carrier.flow (finiteWave a e A s) n i d) 0 0 := by
  apply (flowFlat a e A n i h d).congr_of_eventuallyEq
  filter_upwards with s
  have u := patchAgreement a e s A n i h.1.1
  have v := patchAgreement a e s A (n+1) i h.1
  have x := patchAgreement a e s A n (nb i d) (h.2 d).1
  have y := patchAgreement a e s A (n+1) (nb i d) (h.2 d)
  simp only [Carrier.flow,Carrier.amp,u.1.2,v.1.2,v.2.2,x.1.2,y.1.2,y.2.2]

end LightDeflection.EmptyFar
