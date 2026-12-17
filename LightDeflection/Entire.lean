import LightDeflection.Polar
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology


theorem reachMono (A : Patch) : Monotone (reach A) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [reach]
  exact Finset.subset_union_left

theorem offSupport (a : Launch) (e : ℝ) (A : Patch) (c : ℤ) (s : ℝ)
    (n : ℕ) (i : CubicSite) (hi : i ∉ reach A n) :
    axial (packet a e A c s n) i ∧ axial (packet a e A c s (n+1)) i := by
  have u := compact a e A c s n i hi
  exact ⟨toAxial u.1 (dark a e c s n i),toAxial u.2 (dark a e c s (n+1) i)⟩

private theorem zeroLink {q : History} {n : ℕ} {i : CubicSite}
    (a : axial (q n) i) (b : axial (q (n+1)) i) (c : axial (q (n+2)) i) (d : C19Neighbor) :
    current q n 0 i d = 0 := by
  rw [current,quiet (q:=q) (n:=n) b]
  simp [feed,dc,dp,a.1,c.1,a.2.2.1,c.2.2.1,dotR]

theorem outsideCurrent (a : Launch) (e : ℝ) (A : Patch) (c : ℤ) (s : ℝ)
    {N n : ℕ} (hn : n < N) (i : CubicSite) (hi : i ∉ reach A N) (d : C19Neighbor) :
    current (packet a e A c s) n 0 i d = 0 := by
  have p := offSupport a e A c s n i (fun k => hi (reachMono A hn.le k))
  have r := offSupport a e A c s (n+1) i (fun k => hi (reachMono A hn k))
  exact zeroLink (q:=packet a e A c s) (n:=n) p.1 p.2 r.2 d

theorem noBoundary (a : Launch) (e : ℝ) (A : Patch) (c : ℤ) (s : ℝ)
    (b : ℤ) {D : Patch} {N n : ℕ} (hn : n < N) (cover : reach A N ⊆ D) :
    boundaryMoment (packet a e A c s) b D n = 0 := by
  unfold boundaryMoment
  apply Finset.sum_eq_zero
  intro p hp
  have out := (Finset.mem_filter.mp hp).2
  have h := outsideCurrent a e A c s hn (nb p.1 p.2) (fun k => out (cover k)) (c19Reverse p.2)
  rw [reverseCurrent,neg_eq_zero] at h
  rw [h,mul_zero]

theorem noOmission (a : Launch) (e : ℝ) (A : Patch) (c : ℤ) (s : ℝ)
    {D : Patch} {N : ℕ} (cover : reach A N ⊆ D) (v : C19Neighbor → ℝ) :
    window (packet a e A c s) D N 0 v = window (packet a e A c s) (reach A N) N 0 v := by
  unfold window
  apply Finset.sum_congr rfl
  intro n hn
  symm
  apply Finset.sum_subset cover
  intro i _ hi
  simp [reading,outsideCurrent a e A c s (Finset.mem_range.mp hn) i hi]

/-- At every finite horizon the aperture can include all transverse current
on the infinite lattice, with no missing boundary term. -/
theorem entirePulse (a : Launch) (e : ℝ) (A : Patch) (c : ℤ) (s : ℝ) (b : ℤ) (N : ℕ) :
    let D := reach A N
    let q := packet a e A c s
    window q D N 0 sideways = 2 * (balanceMoment q b D N - balanceMoment q b D 0 -
      ∑ n ∈ Finset.range N, ∑ i ∈ D, arm b i * drift (q n) (q (n+1)) i) := by
  intro D q
  have p := polarWindow (launched a e A c s) b D N
  have h : (∑ n ∈ Finset.range N, crossingCost q b D n) =
      2 * ∑ n ∈ Finset.range N, ∑ i ∈ D, arm b i * drift (q n) (q (n+1)) i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [crossingCost]
    have z : boundaryMoment q b D n = 0 := noBoundary a e A c s b (Finset.mem_range.mp hn) (D:=D) (by exact le_rfl)
    rw [z,zero_add]
  change window q D N 0 sideways + _ = 2 * (balanceMoment q b D N - balanceMoment q b D 0) at p
  rw [h] at p
  linarith only [p]

end LightDeflection.Dynamic
