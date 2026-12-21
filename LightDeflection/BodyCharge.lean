import LightDeflection.MassCalibration
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

/-- A compact disturbance may include both fields. Its reference history
can carry a noncompact longitudinal cloud and the populated source. -/
structure Dressed (q r : ℕ → Q) (A : Patch) : Prop where
  body : Stage1.FreelyEvolves (1/19) q
  background : Stage1.FreelyEvolves (1/19) r
  aligned : ∀ n i, axial (r n) i
  support : ∀ i, i ∉ A → same (q 0) (r 0) i ∧ same (q 1) (r 1) i

variable {q r : ℕ → Q} {A D : Patch}

def excess (q r : ℕ → Q) (n : ℕ) (i : CubicSite) :=
  charge (q n) (q (n+1)) i - charge (r n) (r (n+1)) i

def moment (D : Patch) (u : Shape) (q r : ℕ → Q) (n : ℕ) :=
  ∑ i ∈ D, u i * excess q r n i

theorem fullMoment (b : Dressed q r A) {n : ℕ} (cover : reach A n ⊆ D) (u : Shape) :
    moment D u q r n = moment (reach A n) u q r n := by
  symm
  apply Finset.sum_subset cover
  intro i _ hi
  obtain ⟨a,c⟩ := footprint b.body b.background b.support n i hi
  simp [excess,charge,LeanGauge.Matter.charge,asState,a.1,c.1]

theorem offLink (b : Dressed q r A) {n : ℕ} (cover : reach A n ⊆ D)
    {j : CubicSite} (out : j ∉ D) (i : CubicSite) : flow (q (n+1)) i j = 0 := by
  have y := (footprint b.body b.background b.support n j (fun hj => out (cover hj))).2
  rw [flowArea,axialArea (toAxial y (b.aligned (n+1) j))]
  simp

theorem excessStep (b : Dressed q r A) (n : ℕ) (i : CubicSite) :
    excess q r (n+1) i - excess q r n i =
      (1/19)*∑ d, -2*c19Weight d*flow (q (n+1)) i (nb i d) := by
  have z : ∀ j, flow (r (n+1)) i j = 0 := by
    intro j
    rw [flowArea,axialArea (b.aligned _ i)]
    simp
  unfold excess
  rw [forced b.body n,forced b.background n,sub_sub_sub_comm,continuity,continuity]
  simp [z]

theorem bodyConserved (b : Dressed q r A) {n : ℕ} (cover : reach A n ⊆ D) :
    moment D (fun _ => 1) q r n = moment A (fun _ => 1) q r 0 := by
  induction n with
  | zero => exact fullMoment b cover _
  | succ n ih =>
    have sub := (reachMono A (Nat.le_succ n)).trans cover
    rw [← ih sub]
    apply sub_eq_zero.mp
    unfold moment
    rw [← Finset.sum_sub_distrib]
    simp only [one_mul,excessStep b,← Finset.mul_sum]
    have a := transfer D (q n) (q (n+1))
    unfold across at a
    have h : ∀ i d, (if nb i d ∈ D then (0:ℝ) else
        -2*c19Weight d*flow (q (n+1)) i (nb i d)) = 0 := by
      intro i d
      split
      · rfl
      · rename_i out
        rw [offLink b sub out,mul_zero]
    rw [← Finset.sum_sub_distrib] at a
    simpa only [continuity,← Finset.mul_sum,h,Finset.sum_const_zero,mul_zero] using a

end LightDeflection.Matter
