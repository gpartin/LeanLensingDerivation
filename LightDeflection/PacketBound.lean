import LightDeflection.Quadratic
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

theorem feedQuadratic {q : ℝ → History} (h : ∀ n, regular (fun s => q s n))
    (n : ℕ) (i j : CubicSite) :
    QuadraticAt (fun s => feedPair bothCost (q s) (q 0) n i j) := by
  have w := areaSmooth (x:=fun s => q s (n+1)) (h (n+1)) j
  have p := adjSmooth (x:=fun s => (q s (n+1)).psi i) (y:=fun s => W (q s (n+1)) j)
    ((h (n+1)).2 i) w 0
  have c := adjSmooth (x:=fun s => (q s (n+1)).chi i) (y:=fun s => W (q s (n+1)) j)
    ((h (n+1)).1 i) w 0
  have x : DifferentiableAt ℝ (fun s => pullC (q s (n+1)) i j 0) 0 :=
    ((h (n+1)).1 j 0).sub (p.div_const _)
  have y : DifferentiableAt ℝ (fun s => pullP (q s (n+1)) i j 0) 0 := c.div_const _
  have a : DifferentiableAt ℝ (fun s => dc (q s) n i 0) 0 :=
    ((h (n+2)).1 i 0).sub ((h n).1 i 0)
  have b : DifferentiableAt ℝ (fun s => dp (q s) n i 0) 0 :=
    ((h (n+2)).2 i 0).sub ((h n).2 i 0)
  exact (bothQuadratic x a).plus (bothQuadratic y b)

theorem detectorQuadratic {q : ℝ → History} (h : ∀ n, regular (fun s => q s n))
    (D : Patch) (v : C19Neighbor → ℝ) (n : ℕ) :
    QuadraticAt (fun s => errorAt (q s) (q 0) D v n) := by
  unfold errorAt project
  apply quadraticSum D (fun i s => ∑ d, |v d| * bondCost (feedPair bothCost (q s) (q 0) n) i d)
  intro i
  apply quadraticSum Finset.univ (fun d s => |v d| * bondCost (feedPair bothCost (q s) (q 0) n) i d)
  intro d
  have a := ((feedQuadratic h n i (nb i d)).plus (feedQuadratic h n (nb i d) i)).scale (c19Weight d)
  simpa only [bondCost,div_eq_inv_mul] using (a.scale 2⁻¹).scale |v d|

theorem QuadraticAt.small {f : ℝ → ℝ} (h : QuadraticAt f) :
    Tendsto (fun s => f s / s) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨a,r⟩ := h
  have p := r.mul (tendsto_id.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ))))
  rw [mul_zero] at p
  apply p.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have ne : s ≠ (0:ℝ) := ne_of_gt hs
  change f s / s^2 * s = f s / s
  field_simp

end LightDeflection.Dynamic
