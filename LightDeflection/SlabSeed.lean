import LightDeflection.RangeShot
import LightDeflection.DepthUpdate
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

def slabInput (n k : ℕ) : Slab :=
  ⟨fun l => if l ≤ 0 then 0 else (Stage2.history 0 k).psi 0,
   fun l => if l ≤ 0 then Wave.carrier (mode exampleLaunch)
      (pitchStep n*(l:ℝ) - k*stepAngle n) else (Stage2.history 0 k).chi 0⟩

def lineRun (n : ℕ) := slabOrbit (slabInput n 0) (slabInput n 1)

theorem uniformControl (k : ℕ) (i : CubicSite) :
    (Stage2.history 0 k).psi i = (Stage2.history 0 k).psi 0 ∧
    (Stage2.history 0 k).chi i = (Stage2.history 0 k).chi 0 := by
  obtain ⟨a,b,c,d⟩ := gravityAxial 0 k i
  obtain ⟨e,f,g,h⟩ := gravityAxial 0 k 0
  obtain ⟨r,t⟩ := ambient i k
  obtain ⟨v,w⟩ := ambient 0 k
  constructor
  · funext x
    fin_cases x
    · exact c.trans g.symm
    · exact d.trans h.symm
    · exact t.trans w.symm
  · funext x
    fin_cases x
    · exact a.trans e.symm
    · exact b.trans f.symm
    · exact r.trans v.symm

theorem initialSlab (D n k : ℕ) (hk : k = 0 ∨ k = 1)
    (i : CubicSite) (hi : i ∈ aperture D n) :
    same ((testShot D n).run k) (spread (slabInput n k)) i := by
  have angle : (beam exampleLaunch (pitchStep n) k).chi i =
      Wave.carrier (mode exampleLaunch) (pitchStep n * (depth i:ℝ) - k*stepAngle n) := by
    change Wave.carrier (mode exampleLaunch) (waveAngle (pitchStep n) k i) = _
    congr 1
    simp [waveAngle,stepAngle,LeanDirac.latticePhase,Fin.sum_univ_three,Wave.scale,
      LightDeflection.Dynamic.direction,depth]
    ring
  have u := uniformControl k i
  have dz : depth 0 = 0 := rfl
  by_cases l : depth i ≤ 0
  · rcases hk with rfl|rfl <;>
      simp [same,Shot.run,testShot,packet,cross,evolve,source,LightDeflection.Dynamic.join,
        prepared,spread,slabInput,dz,l,hi,angle]
  · rcases hk with rfl|rfl <;>
      simp [same,Shot.run,testShot,packet,cross,evolve,source,LightDeflection.Dynamic.join,
        prepared,spread,slabInput,dz,l,u.1,u.2]

end LightDeflection.Receiver
