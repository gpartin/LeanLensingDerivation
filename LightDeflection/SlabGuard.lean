import LightDeflection.SlabSeed
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

theorem exactInside (D n k : ℕ) (i : CubicSite)
    (guard : ∀ r, |i r| + k ≤ ((D:ℤ)+3)*n) :
    same ((testShot D n).run k) (spread (lineRun n k)) i ∧
    same ((testShot D n).run (k+1)) (spread (lineRun n (k+1))) i := by
  induction k generalizing i with
  | zero =>
    have hi := (inBox D n i).mpr (by intro r; simpa using guard r)
    exact ⟨initialSlab D n 0 (Or.inl rfl) i hi,initialSlab D n 1 (Or.inr rfl) i hi⟩
  | succ k ih =>
    obtain ⟨u,v⟩ := ih i (by intro r; have := guard r; omega)
    refine ⟨v,?_⟩
    have f : Stage1.FreelyEvolves Wave.tick (testShot D n).run := launched _ _ _ _ _
    have t : spread (lineRun n (k+2)) =
        advance Wave.tick (spread (lineRun n k)) (spread (lineRun n (k+1))) := by
      rw [stepExact]; rfl
    rw [forced f k,t]
    apply locality _ u v
    intro d
    apply (ih (nb i d) ?_).2
    intro r
    rw [stepAt]
    have b : ∀ (a : Fin 3) (j : C19Neighbor), |c19Coord a j| ≤ 1 := by decide
    have h := abs_add_le (i r) (c19Coord r d)
    have := b r d
    have e := guard r
    omega

theorem stationExact (D n m k : ℕ) (hm : m ≤ 2*n) (hk : k ≤ D*n) :
    let p := testShot D n
    let l := 2*(m:ℤ)
    (p.run (k+1)).psi (p.station m) = (lineRun n (k+1)).psi l ∧
    (p.run (k+1)).chi (p.station m) = (lineRun n (k+1)).chi l := by
  intro p l
  have g : ∀ r, |(p.station m) r| + k ≤ ((D:ℤ)+3)*n := by
    intro r
    change |nose 0 m r| + k ≤ _
    rw [onAxis,add_mul]
    fin_cases r <;> simp <;> omega
  have h := (exactInside D n k (p.station m) g).2
  have d : depth (p.station m) = l := by
    rw [p.rangeLaw,show depth p.j = 0 by rfl,zero_add]
  change (p.run (k+1)).psi (p.station m) = (lineRun n (k+1)).psi (depth (p.station m)) ∧
    (p.run (k+1)).chi (p.station m) = (lineRun n (k+1)).chi (depth (p.station m)) at h
  rw [d] at h
  exact h

end LightDeflection.Receiver
