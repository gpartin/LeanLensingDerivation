import LightDeflection.Reduced
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction

def adjusted (q : History) (b : ℤ) (D : Patch) (n : ℕ) :=
  balanceMoment q b D n - ∑ i ∈ D, arm b i * selfPotential (q n) i

def accumulatedRest (q : History) (b : ℤ) (D : Patch) (N : ℕ) :=
  ∑ n ∈ Finset.range N, ∑ i ∈ D, arm b i * remaining (q n) (q (n+1)) i

private theorem allChanges (q : History) (b : ℤ) (D : Patch) (N : ℕ) :
    (∑ n ∈ Finset.range N, changingMoment q b D n) =
    (∑ i ∈ D, arm b i * selfPotential (q N) i) -
    (∑ i ∈ D, arm b i * selfPotential (q 0) i) + accumulatedRest q b D N := by
  let U := fun n => ∑ i ∈ D, arm b i * selfPotential (q n) i
  have step (n : ℕ) : changingMoment q b D n = U (n+1) - U n +
      ∑ i ∈ D, arm b i * remaining (q n) (q (n+1)) i := by
    simp only [changingMoment,loadSplit,mul_add,mul_sub,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,U]
  simp_rw [step]
  rw [Finset.sum_add_distrib,Finset.sum_range_sub U]
  rfl

/-- At every finite time the signed component-0 reading on any covering
aperture admits a test with no unknown boundary work and no decay premise. -/
theorem allSitesTest (a : Launch) (e : ℝ) (A : Patch) (c : ℤ) (s : ℝ) (b : ℤ)
    {D : Patch} {N : ℕ} (cover : reach A N ⊆ D) :
    let R := reach A N
    let q := packet a e A c s
    window q D N 0 sideways < 0 ↔
      adjusted q b R N - adjusted q b R 0 < accumulatedRest q b R N := by
  intro R q
  rw [noOmission a e A c s cover,fieldBalance a e A c s b N]
  change 2 * (balanceMoment q b R N - balanceMoment q b R 0 -
    ∑ n ∈ Finset.range N, changingMoment q b R n) < 0 ↔ _
  rw [allChanges]
  unfold adjusted
  constructor <;> intro h <;> linarith only [h]

end LightDeflection.Dynamic
