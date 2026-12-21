import LightDeflection.DepthFlux
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

def axisCell (z : ℕ) : CubicSite := ![0, ((z:ℤ) - z/2), (z:ℤ)/2]

theorem axisDepth (z : ℕ) : depth (axisCell z) = z := by
  change (z:ℤ) - z/2 + z/2 = _
  omega

theorem fluxStep (D n k z : ℕ) (hk : k < D*n) (hz : z ≤ 4*n) :
    let q := (testShot D n).run
    let i := axisCell z
    Carrier.energy q (k+1) i - Carrier.energy q k i =
      Carrier.exchange q k i + (through n k z - through n k (z+1)) := by
  intro q i
  have g (r : Fin 3) : |i r| ≤ 2*(n:ℤ) := by
    fin_cases r <;> simp [i,axisCell,abs_le] <;> omega
  have near (j : CubicSite) (u : ∀ r, |j r| ≤ 2*(n:ℤ)+1) :
      Carrier.amp q k j = valueAt n k (depth j) ∧
      Carrier.amp q (k+1) j = valueAt n (k+1) (depth j) ∧
      Carrier.amp q (k+2) j = valueAt n (k+2) (depth j) := by
    have w : ∀ r, |j r| + (↑(k+1:ℕ):ℤ) ≤ ((D:ℤ)+3)*n := by
      intro r
      rw [add_mul]
      have a := u r
      have : 0 < n := Nat.pos_of_ne_zero (by intro h; simp [h] at hk)
      omega
    have a := exactInside D n k j (by intro r; have := w r; omega)
    have b := exactInside D n (k+1) j w
    exact ⟨congrFun a.1.2 0,congrFun a.2.2 0,congrFun b.2.2 0⟩
  have here := near i (by intro r; have := g r; omega)
  have f : Stage1.FreelyEvolves Wave.tick q := launched _ _ _ _ _
  rw [Carrier.balance f]
  apply congrArg (Carrier.exchange q k i + ·)
  have e : depth i = (z:ℤ) := axisDepth z
  rw [← e,← divergence]
  apply Finset.sum_congr rfl
  intro d _
  have t := near (nb i d) (by
    intro r
    rw [stepAt]
    have h : ∀ (a : Fin 3) (b : C19Neighbor), |c19Coord a b| ≤ 1 := by decide
    have l := h r d
    have x := g r
    have b := abs_add_le (i r) (c19Coord r d)
    omega)
  rw [Carrier.flow,here.1,here.2.1,here.2.2,t.1,t.2.1,t.2.2]
  rfl

end LightDeflection.Receiver
