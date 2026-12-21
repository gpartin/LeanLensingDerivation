import LightDeflection.BodyCore
import LightDeflection.BodyCalibration
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

variable {q b : ℕ → Q} {A : Patch}

/-- An incoming field cannot change the local charge on the first
time pair that differs from the reference. The old wedge is zero. -/
theorem chargeLag (c : Dressed q b A) (n : ℕ) (i : CubicSite)
    (out : i ∉ reach A n) : excess q b (n+1) i = 0 := by
  obtain ⟨u,w⟩ := footprint c.body c.background c.support n i out
  have zero : excess q b n i = 0 := by
    simp [excess,charge,LeanGauge.Matter.charge,asState,u.1,w.1]
  have z (j) : flow (q (n+1)) i j = 0 := by
    rw [flowArea,axialArea (toAxial w (c.aligned _ i))]
    simp
  simpa [zero,z] using excessStep c n i

theorem laggedMoment (c : Dressed q b A) (n : ℕ) (u : Shape) :
    moment (reach A (n+1)) u q b (n+1) = moment (reach A n) u q b (n+1) := by
  symm
  apply Finset.sum_subset (reachMono A (Nat.le_succ n))
  intro i _ hi
  rw [chargeLag c n i hi,mul_zero]

theorem behindFront (c : Dressed q b A) (n : ℕ) :
    moment (reach A n) (fun _ => 1) q b (n+1) = amount A q b := by
  rw [← laggedMoment c n]
  exact bodyConserved c (Finset.Subset.refl _)

/-- Signed current across a fixed boundary, positive inward. -/
def leak (q : ℕ → Q) (D : Patch) (n : ℕ) :=
  across D (flow (q (n+1)))

theorem chargeBudget (c : Dressed q b A) (D : Patch) (n : ℕ) :
    moment D (fun _ => 1) q b (n+1) - moment D (fun _ => 1) q b n =
      (1/19) * leak q D n := by
  have a := transfer D (q n) (q (n+1))
  rw [← Finset.sum_sub_distrib] at a
  unfold moment
  rw [← Finset.sum_sub_distrib]
  simpa only [one_mul,excessStep c,continuity,leak] using a

theorem retainedCharge (c : Dressed q b A) {D : Patch} (cover : A ⊆ D) (N : ℕ) :
    moment D (fun _ => 1) q b N =
      amount A q b + (1/19) * ∑ n ∈ Finset.range N, leak q D n := by
  induction N with
  | zero =>
    rw [fullMoment c (n:=0) cover]
    simp [reach,amount]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith [chargeBudget c D n]

end LightDeflection.Matter
