import LightDeflection.Entry

noncomputable section
namespace LightDeflection
open LeanMetric LeanDirac LeanEinstein

/-- On the *same* linearized history, a χ-only incident signal enters
the occupied side in χ, then creates transverse Ψ one layer deeper.
The first receiver permits arbitrary constructive/destructive interference
except exact cancellation. The second has one earliest incoming bond. -/
theorem passage {S : Type} {G : C19Lattice S} {h : ℝ} {r p u v : ℕ → S → ℂ}
    {dist : S → ℕ} (q : Pulse G h r p u v dist) (hh : h ≠ 0)
    (y : S) (m : C19Neighbor) (x : S) (atX : G.neighbor y m = x)
    (dx : dist x = 1) (dy : dist y = 2)
    (others : ∀ d, d ≠ m → 2 ≤ dist (G.neighbor y d))
    (vac : ∀ i, dist i = 0 → p 1 i = 0 ∧ v 1 i = 0)
    (illum : lap G (u 1) x ≠ 0) (matter : p 2 x ≠ 0) (live : r 2 y ≠ 0) :
    u 2 x ≠ 0 ∧ v 2 x = 0 ∧ v 3 y ≠ 0 := by
  have clean (d : C19Neighbor) : LeanMetric.area (r 1) (p 1) (u 1) (v 1) (G.neighbor x d) = 0 := by
    by_cases k : dist (G.neighbor x d) = 0
    · obtain ⟨a,b⟩ := vac _ k
      simp [LeanMetric.area,a,b]
    · obtain ⟨a,b⟩ := q.seed (G.neighbor x d) (by omega)
      simp [LeanMetric.area,a,b]
  obtain ⟨a,b⟩ := q.quiet x
  obtain ⟨c,d⟩ := q.seed x dx.ge
  obtain ⟨j,k⟩ := firstArrival G h (r 1) (p 1) (u 0) (v 0) (u 1) (v 1) x a b c d clean
  have pos : u 2 x ≠ 0 := by
    rw [(q.evolves 0 x).1,j]
    exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hh)) illum
  have zero : v 2 x = 0 := (q.evolves 0 x).2.trans k
  refine ⟨pos,zero,?_⟩
  obtain ⟨e,f⟩ := before_front q 2 y dy.ge
  rw [(q.evolves 1 y).2]
  apply converted G hh (r 2) (p 2) (u 1) (v 1) (u 2) (v 2) y m
    (q.seed y (by omega)).2 e f live (atX.symm ▸ matter) (atX.symm ▸ pos) (atX.symm ▸ zero)
  intro n hn
  obtain ⟨l,o⟩ := before_front q 2 _ (others n hn)
  simp [LeanMetric.area,l,o]

/-- A flat empty patch in an aligned common-load exterior would require
K=0. The point family's fixed positive χ load forbids this identification. -/
theorem noFlatVacuum :
    0 < Stage2.K ∧ ¬ (Stage2.w (19^2) + 0 - Stage2.K)*19 = 0 := by
  norm_num [Stage2.K,Stage2.bath,Stage2.slope,Stage2.w]

end LightDeflection
