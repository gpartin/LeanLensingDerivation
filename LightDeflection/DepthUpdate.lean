import LightDeflection.ClockReading
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

/-- Positive C19 Laplacian, compressed along (0,1,1). -/
def slabLap (f : ℤ → C3) (l : ℤ) : C3 := fun r =>
  18*f l r - 8*(f (l-1) r + f (l+1) r) - (f (l-2) r + f (l+2) r)

theorem compress (f : ℤ → C3) (i : CubicSite) :
    lap (f ∘ depth) i = slabLap f (depth i) := by
  funext k
  change (∑ d : C19Neighbor, (c19Weight d:ℂ) *
    (f (depth i) k - f (depth (nb i d)) k)) = _
  simp_rw [stepDepth]
  norm_num [slabLap,c19Weight,c19Coord,C19Neighbor,Fin.sum_univ_succ,sub_eq_add_neg]
  ring

abbrev Slab := State ℤ
def spread (q : Slab) : Q := ⟨q.psi ∘ depth, q.chi ∘ depth⟩

def slabStep (x y : Slab) : Slab :=
  let g := slabLap (fun l => wedge (y.chi l) (y.psi l))
  ⟨fun l => advanceRow Wave.tick (x.psi l) (y.psi l) (kickP (y.psi l) (y.chi l) (g l)),
   fun l => advanceRow Wave.tick (x.chi l) (y.chi l)
      (kickC (y.psi l) (y.chi l) (g l) (slabLap y.chi l))⟩

theorem stepExact (x y : Slab) :
    advance Wave.tick (spread x) (spread y) = spread (slabStep x y) := by
  have u : W (spread y) = (fun l => wedge (y.chi l) (y.psi l)) ∘ depth := rfl
  unfold advance
  simp only [u,compress,show (spread y).chi = y.chi ∘ depth from rfl]
  rfl

def slabOrbit (x y : Slab) : ℕ → Slab
  | 0 => x
  | 1 => y
  | k+2 => slabStep (slabOrbit x y k) (slabOrbit x y (k+1))

theorem exactOrbit (x y : Slab) (k : ℕ) :
    evolve Wave.tick (spread x) (spread y) k = spread (slabOrbit x y k) := by
  induction k using Nat.twoStepInduction with
  | zero | one => rfl
  | more k h g => rw [evolve,h,g,stepExact,slabOrbit]

end LightDeflection.Receiver
