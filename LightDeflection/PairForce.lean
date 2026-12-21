import LightDeflection.PairDirection
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

def launchField (j : CubicSite) (s : ℝ) : Field := Carrier.amp (lit (setup j) s)

/-- The exact acceleration increment including the spring, on-site force
and the directed area coupling. Time n uses the state at n+1. -/
def increment (j : CubicSite) (s : ℝ) : Field := fun n i =>
  let q := lit (setup j) s (n+1)
  (Wave.tick:ℂ)^2 * (Carrier.forcing q i + 2*bonds i (fun l => q.chi l 0))

theorem initialParity (j : CubicSite) (s : ℝ) (i : CubicSite) (n : ℕ)
    (h : n = 0 ∨ n = 1) : oddPart (lateral j) (launchField j s) n i = 0 := by
  have mem := flipMember (lateral j) (tandem j) i
  rw [tandemSymmetry] at mem
  have z (k l) := (gravityAxial s k l).1
  unfold oddPart
  suffices launchField j s n i = launchField j s n (mirror (lateral j) i) by
    rw [this,sub_self,zero_div]
  change (packet exampleLaunch (Real.pi/3) (tandem j) (depth j) s n).chi i 0 =
    (packet exampleLaunch (Real.pi/3) (tandem j) (depth j) s n).chi (mirror (lateral j) i) 0
  rcases h with rfl|rfl <;> by_cases hi : depth i ≤ depth j <;>
    simp [packet,cross,join,evolve,source,
      prepared,sameDepth,hi,mem,samePhase,z,vacuum]

theorem nativeStep (j : CubicSite) (s : ℝ) (i : CubicSite) (n : ℕ) :
    launchField j s (n+2) i = 2*launchField j s (n+1) i - launchField j s n i +
      increment j s n i := by
  have h : Stage1.FreelyEvolves Wave.tick (lit (setup j) s) := launched _ _ _ _ _
  unfold launchField Carrier.amp increment
  rw [forced h n]
  simp only [advance,advanceRow,Carrier.kickSplit]

def twiceSummed (g : Field) : Field := fun n i =>
  ∑ m ∈ Finset.range (n-1), ∑ k ∈ Finset.range (m+1), g k i

theorem oddHistory (j : CubicSite) (s : ℝ) :
    oddPart (lateral j) (launchField j s) =
      twiceSummed (oddPart (lateral j) (increment j s)) := by
  let f := oddPart (lateral j) (launchField j s)
  let g := oddPart (lateral j) (increment j s)
  funext n i
  have step (m : ℕ) : f (m+2) i = 2*f (m+1) i - f m i + g m i := by
    simp only [f,g,oddPart,nativeStep j s i m,nativeStep j s (mirror (lateral j) i) m]
    ring
  have vel (m : ℕ) : f (m+1) i - f m i = ∑ k ∈ Finset.range m, g k i := by
    induction m with
    | zero =>
      simp [f,initialParity j s i 0 (Or.inl rfl),initialParity j s i 1 (Or.inr rfl)]
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih,step]; ring
  cases n with
  | zero => simp [twiceSummed,initialParity j s i 0 (Or.inl rfl)]
  | succ n =>
    change f (n+1) i = twiceSummed g (n+1) i
    simp only [twiceSummed,Nat.add_sub_cancel,← vel]
    have h := Finset.sum_range_sub (fun m => f (m+1) i) n
    simpa [f,initialParity j s i 1 (Or.inr rfl)] using h.symm
end LightDeflection.Dynamic.Flyby.Modes
