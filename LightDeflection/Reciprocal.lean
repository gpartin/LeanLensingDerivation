import LightDeflection.TransitRecord
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

/-- Two timing records from the same pulse. The second shot is the
spatial inverse, exchanging the stations in the zero-source control. -/
def historyStamp (q : History) (i : CubicSite) (N : ℕ) :=
  let I := fun k => signalPower ((q (k+1)).chi i) ((q (k+1)).psi i)
  (∑ k ∈ Finset.range (N+1), I k * watch q i k) /
    ∑ k ∈ Finset.range (N+1), I k

theorem stampAt (p : Shot) (m N : ℕ) :
    historyStamp p.run (p.station m) N = stamp p m N 0 := rfl

theorem flipClock (c : ℤ) (q : History) (i : CubicSite) (N : ℕ) :
    historyStamp (backwards c q) i N = historyStamp q (invertAt c i) N := rfl

theorem flipPair (D n : ℕ) :
    let p := testShot D n
    invertAt (3*n) (p.station n) = p.station (2*n) ∧
    invertAt (3*n) (p.station (2*n)) = p.station n := by
  change invertAt (3*n) (nose 0 n) = nose 0 (2*n) ∧
    invertAt (3*n) (nose 0 (2*n)) = nose 0 n
  rw [onAxis,onAxis]
  constructor <;> funext j <;> fin_cases j <;> simp [invertAt] <;> ring

def legTime (D n : ℕ) :=
  let p := testShot D n
  pitchStep n * (stamp p (2*n) (D*n) 0 - stamp p n (D*n) 0)

def reciprocalTime (D n : ℕ) (offsetA offsetB : ℝ) :=
  let p := testShot D n
  let a := p.station n
  let b := p.station (2*n)
  let reverse := backwards (3*n) p.run
  pitchStep n / 2 *
    ((historyStamp p.run b (D*n) + offsetB - (historyStamp p.run a (D*n) + offsetA)) +
    (historyStamp reverse a (D*n) + offsetA - (historyStamp reverse b (D*n) + offsetB)))

theorem reciprocal (D n : ℕ) (offsetA offsetB : ℝ) :
    Stage1.FreelyEvolves Wave.tick (backwards (3*n) (testShot D n).run) ∧
    reciprocalTime D n offsetA offsetB = legTime D n := by
  refine ⟨reversedFree _ (launched _ _ _ _ _),?_⟩
  obtain ⟨x,y⟩ := flipPair D n
  simp only [reciprocalTime,legTime,flipClock,x,y,stampAt]
  ring

theorem bothRecorded (D n : ℕ) (h : 2 ≤ D) (hn : 0 < n) :
    0 < weight (testShot D n) n (D*n) 0 ∧ 0 < weight (testShot D n) (2*n) (D*n) 0 := by
  have j := Nat.mul_le_mul_right n h
  have r := passageFinite (testShot D n) hn (show n ≤ D*n by omega)
  have t := passageFinite (testShot D n) (by omega : 0 < 2*n) j
  exact ⟨r.1.trans_le r.2,t.1.trans_le t.2⟩

end LightDeflection.Receiver
