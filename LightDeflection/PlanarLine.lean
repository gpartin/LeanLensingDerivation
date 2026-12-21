import LightDeflection.RecordBounds
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def inPlane (x : Slab) := ∀ z, x.chi z 1 = 0 ∧ x.psi z 1 = 0

theorem planeSeed (n k : ℕ) : inPlane (slabInput n k) := by
  intro z
  have h := gravityAxial 0 k 0
  by_cases u : z ≤ 0
  · simp [slabInput,u,Wave.carrier,Wave.profile,Wave.tangent,mode]
    rfl
  · simp [slabInput,u,h.2.1,h.2.2.2]

theorem planeStep {x y : Slab} (a : inPlane x) (b : inPlane y) :
    inPlane (slabStep x y) := by
  intro z
  let g := slabLap (fun l => wedge (y.chi l) (y.psi l))
  have u (l : ℤ) : wedge (y.chi l) (y.psi l) 0 = 0 ∧
      wedge (y.chi l) (y.psi l) 2 = 0 := by simp [wedge,(b l).1,(b l).2]
  have w : g z 0 = 0 ∧ g z 2 = 0 := by simp [g,slabLap,fun l => (u l).1,fun l => (u l).2]
  have c : slabLap y.chi z 1 = 0 := by simp [slabLap,fun l => (b l).1]
  change advanceRow Wave.tick (x.chi z) (y.chi z)
    (kickC (y.psi z) (y.chi z) (g z) (slabLap y.chi z)) 1 = 0 ∧
    advanceRow Wave.tick (x.psi z) (y.psi z) (kickP (y.psi z) (y.chi z) (g z)) 1 = 0
  simp [advanceRow,kickP,kickC,c3Add,c3ScaleReal,adj,w.1,w.2,c,(a z).1,(a z).2,(b z).1,(b z).2]

theorem planarRun (n k : ℕ) : inPlane (lineRun n k) := by
  induction k using Nat.twoStepInduction with
  | zero => exact planeSeed n 0
  | one => exact planeSeed n 1
  | more k a b => exact planeStep a b

theorem planarClock (n m j : ℕ) (hm : m ≤ 2*n) (hj : m+j ≤ 76*n) :
    let x := (lineRun n (m+j+1)).chi (2*m)
    tickPart (testShot 76 n) m j =
      Wave.tick * (Real.sqrt (Complex.normSq (x 0) + Complex.normSq (x 2))/19) := by
  intro x
  rw [tickExact]
  change Wave.tick * (Real.sqrt (density _) / 19) = _
  rw [(stationExact 76 n m (m+j) hm hj).2]
  simp [density,Fin.sum_univ_three,x,(planarRun n (m+j+1) (2*m)).1]

end LightDeflection.Receiver
