import LightDeflection.ForcePlane
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (L : Window) (j : CubicSite) (s : ℝ)

def kickSum (n : ℕ) (i : CubicSite) :=
  swing (L.read (gapField j s)) 0 i +
    Memory.impulse (fun k => L.read (gapForce j s) k i) n

theorem kickSpeed (n : ℕ) (i : CubicSite) :
    kickSum L j s n i = swing (L.read (gapField j s)) n i :=
  (Memory.memory (filteredLaw j s L i) n).1.symm

def impulseLink (i l : CubicSite) (n : ℕ) :=
  let e := shared L j s
  dotR (e n l + e (n+1) l) (kickSum L j s n i) -
  dotR (e n i + e (n+1) i) (kickSum L j s n l)

def directionalStep (i l : CubicSite) (n : ℕ) :=
  let e := shared L j s
  let o := L.read (gapField j s)
  (impulseLink L j s i l n + impulseLink L j s i l (n+1) +
    edgeTerm e o i l (n+2) - edgeTerm e o i l n)/2

theorem fromImpulse (i l : CubicSite) (n : ℕ) :
    crossSample (shared L j s) (L.read (gapField j s)) i l n = directionalStep L j s i l n := by
  rw [polarizedStep]
  simp only [directionalStep,impulseLink,kickSpeed,pairSpeed]

def layer (j : CubicSite) (n : ℕ) (t : ℤ) (w : Bond) (f : CubicSite → CubicSite → ℝ) :=
  plane (cover j (n+1)) t w (fun i d => c19Weight d * f i (nb i d))

def powerStep (t : ℤ) (n : ℕ) :=
  layer j n t mass (fun i l => sample (L.read (launchField j s)) i l n)

def sideStep (t : ℤ) (n : ℕ) :=
  layer j n t (offset (lateral j)) (fun i l => directionalStep L j s i l n)

theorem wider (n : ℕ) (t : ℤ) (w : Bond) :
    collected L j n t w s =
      plane (cover j (n+1)) t w (accumulated (L.read (launchField j s)) n) := by
  have a := reachMono (tandem j) (show n+5 ≤ n+1+5 by omega)
  have sub : cover j n ⊆ cover j (n+1) :=
    Finset.union_subset_union a (Finset.image_mono (mirror (lateral j)) a)
  unfold collected plane
  apply Finset.sum_subset sub
  intro i _ hi
  simp [offWindow L j n s hi]

theorem layerChange (t : ℤ) (n : ℕ) (w : Bond) :
    collected L j (n+1) t w s - collected L j n t w s =
      layer j n t w (fun i l => sample (L.read (launchField j s)) i l n) := by
  rw [wider L j s n, collected,layer]
  simp only [plane,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro d _
  split
  · simp only [accumulated,Finset.sum_range_succ,sample]
    ring
  · ring

theorem powerChange (t : ℤ) (n : ℕ) :
    collected L j (n+1) t mass s - collected L j n t mass s = powerStep L j s t n :=
  layerChange L j s t n mass

theorem sideChange (t : ℤ) (n : ℕ) :
    contrast L j (n+1) t s - contrast L j n t s = sideStep L j s t n := by
  let D := cover j (n+1)
  let f := L.read (launchField j s)
  have eq (k : ℕ) : moment D (lateral j) k t f =
      mixed D (lateral j) k t (shared L j s) (L.read (gapField j s)) := by
    rw [lateralResponse (coverSym j (n+1)),show oddPart (lateral j) f =
      L.read (gapField j s) from readOdd _ _ _]
    rfl
  rw [fromForces,fromForces,wider L j s n]
  change moment D (lateral j) (n+1) t f - moment D (lateral j) n t f = _
  rw [eq,eq,sideStep,layer]
  simp only [mixed,moment,plane,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro d _
  split
  · rw [← fromImpulse]
    simp only [accumulated,Finset.sum_range_succ,crossSample,sample]
    ring
  · ring

theorem allSteps (t : ℤ) (N : ℕ) :
    (∑ n ∈ Finset.range N, powerStep L j s t n) = collected L j N t mass s ∧
    (∑ n ∈ Finset.range N, sideStep L j s t n) = contrast L j N t s := by
  have z (w) : collected L j 0 t w s = 0 := by simp [collected,plane,accumulated]
  simp only [← powerChange,← sideChange]
  rw [Finset.sum_range_sub (fun n => collected L j n t mass s),
    Finset.sum_range_sub (fun n => contrast L j n t s)]
  simp only [fromForces,z,sub_zero,and_self]

end LightDeflection.Dynamic.Flyby.Modes
