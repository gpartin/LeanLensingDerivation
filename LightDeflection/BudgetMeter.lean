import LightDeflection.BudgetSum
noncomputable section
namespace LightDeflection.Receiver
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000
open LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LightDeflection.EntranceTiming
open LightDeflection.PulseSpeed

def finiteLinks (n k z : ℕ) (t : ℤ) :=
  ∑ d, if depth (nb (axisCell z) d) < t then
    Carrier.flow (testShot 76 n).run k (axisCell z) d else 0

def actualCut (n z : ℕ) :=
  ∑ k ∈ Finset.range (76*n), (finiteLinks n k z z + finiteLinks n k (z+1) z)

theorem protectedLinks (n k z : ℕ) (hn : 2 ≤ n) (hk : k < 76*n)
    (hz : z ≤ 4*n+1) (t : ℤ) :
    finiteLinks n k z t =
      let f := fun y => if y < t then pairFlow n k z y else 0
      6*f z + 8*(f (z-1)+f (z+1)) + f (z-2) + f (z+2) := by
  let q := (testShot 76 n).run
  let i := axisCell z
  let f := fun y => if y < t then pairFlow n k z y else 0
  have u := Receiver.layerSum f i
  rw [show depth i = z from axisDepth z] at u
  refine Eq.trans ?_ u
  have g (r : Fin 3) : |i r| ≤ 2*(n:ℤ)+1 := by
    fin_cases r <;> simp [i,axisCell,abs_le] <;> omega
  have a (j : CubicSite) (w : ∀ r, |j r| ≤ 2*(n:ℤ)+2) :
      Carrier.amp q k j = valueAt n k (depth j) ∧
      Carrier.amp q (k+1) j = valueAt n (k+1) (depth j) ∧
      Carrier.amp q (k+2) j = valueAt n (k+2) (depth j) := by
    have x := exactInside 76 n k j (by intro r; have := w r; omega)
    have y := exactInside 76 n (k+1) j (by intro r; have := w r; omega)
    exact ⟨congrFun x.1.2 0,congrFun x.2.2 0,congrFun y.2.2 0⟩
  have l := a i (by intro r; have := g r; omega)
  rw [show depth i = z from axisDepth z] at l
  unfold finiteLinks
  apply Finset.sum_congr rfl
  intro d _
  have r := a (nb i d) (by
    intro b
    rw [stepAt]
    have h : ∀ (v : Fin 3) (s : C19Neighbor), |c19Coord v s| ≤ 1 := by decide
    have := abs_add_le (i b) (c19Coord b d)
    have := h b d
    have := g b
    omega)
  change (if depth (nb i d) < t then Carrier.flow q k i d else 0) = _
  simp only [f,Carrier.flow,l.1,l.2.1,l.2.2,r.1,r.2.1,r.2.2,pairFlow]
  split <;> simp

theorem cutMatch (n z : ℕ) (hn : 2 ≤ n) (hz : z ≤ 4*n) :
    actualCut n z = netCut n (76*n) z := by
  unfold actualCut netCut
  apply Finset.sum_congr rfl
  intro k hk
  have a := Finset.mem_range.mp hk
  rw [protectedLinks n k _ hn a (by omega),protectedLinks n k _ hn a (by omega)]
  simp only [Nat.cast_add,Nat.cast_one,through]
  split_ifs <;> try omega
  rw [show (z:ℤ)+1-2 = z-1 by omega]; ring

end LightDeflection.Receiver
