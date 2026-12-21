import LightDeflection.TransitRecord
import LightDeflection.SlabGuard
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

def linePower (n m k : ℕ) :=
  let x := lineRun n (k+1)
  signalPower (x.chi (2*m)) (x.psi (2*m))

def lineTime (n m k : ℕ) :=
  Wave.tick * ∑ l ∈ Finset.range k,
    Real.sqrt (density ((lineRun n (l+1)).chi (2*m))) / 19

def lineWeight (D n m : ℕ) := ∑ k ∈ Finset.range (D*n+1), linePower n m k

def lineStamp (D n m : ℕ) :=
  (∑ k ∈ Finset.range (D*n+1), linePower n m k * lineTime n m k) / lineWeight D n m

theorem powerExact {D n m k : ℕ} (hm : m ≤ 2*n) (hk : k ≤ D*n) :
    powerAt (testShot D n) m 0 k = linePower n m k := by
  let p := testShot D n
  obtain ⟨u,v⟩ := stationExact D n m k hm hk
  change signalPower ((p.run (k+1)).chi (p.station m)) ((p.run (k+1)).psi (p.station m)) = _
  rw [v,u]; rfl

theorem clockExact {D n m k : ℕ} (hm : m ≤ 2*n) (hk : k ≤ D*n) :
    (testShot D n).time m k = lineTime n m k := by
  let p := testShot D n
  unfold Shot.time watch lineTime
  apply congrArg (Wave.tick * ·)
  apply Finset.sum_congr rfl
  intro l hl
  have u := (stationExact D n m l hm ((Finset.mem_range.mp hl).le.trans hk)).2
  change Real.sqrt (density ((p.run (l+1)).chi (p.station m))) / 19 = _
  rw [u]

theorem stationReduction (D n m : ℕ) (hm : m ≤ 2*n) :
    weight (testShot D n) m (D*n) 0 = lineWeight D n m ∧
    stamp (testShot D n) m (D*n) 0 = lineStamp D n m := by
  have e : weight (testShot D n) m (D*n) 0 = lineWeight D n m :=
    Finset.sum_congr rfl fun _ h => powerExact hm (Nat.le_of_lt_succ (Finset.mem_range.mp h))
  refine ⟨e,?_⟩
  rw [stamp,e,lineStamp]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have t := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [powerExact hm t]
  exact congrArg (linePower n m k * ·) (clockExact hm t)

end LightDeflection.Receiver
