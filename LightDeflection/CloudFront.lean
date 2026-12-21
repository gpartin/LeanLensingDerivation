import LightDeflection.BodyCore
import LightDeflection.BodyCalibration
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

/-- An arbitrary nonlinear release, already matched to the axial exterior
beyond the chosen diagonal. The interior need not be a plane wave. -/
structure CoreEdge (q b : ℕ → Q) (j : CubicSite) : Prop where
  free : Stage1.FreelyEvolves Wave.tick q
  bath : Bath b
  start : ∀ i, depth j < depth i → same (q 0) (b 0) i ∧ same (q 1) (b 1) i
  live : Live (q 1) j

variable {q b : ℕ → Q} {j : CubicSite}

theorem CoreEdge.glue (c : CoreEdge q b j) : cross (depth j) q b = q := by
  have eq (n : ℕ) (h : n ≤ 1) : join (depth j) (q n) (b n) = q n := by
    have t (i : CubicSite) (hi : depth j < depth i) : same (q n) (b n) i := by
      interval_cases n
      · exact (c.start i hi).1
      · exact (c.start i hi).2
    have p : (fun i => if depth i ≤ depth j then (q n).psi i else (b n).psi i) =
        (q n).psi := by
      funext i
      split
      · rfl
      · rename_i bad; exact (t i (lt_of_not_ge bad)).1.symm
    have r : (fun i => if depth i ≤ depth j then (q n).chi i else (b n).chi i) =
        (q n).chi := by
      funext i
      split
      · rfl
      · rename_i bad; exact (t i (lt_of_not_ge bad)).2.symm
    unfold LightDeflection.Dynamic.join
    rw [p,r]
  funext n
  induction n using Nat.twoStepInduction with
  | zero => exact eq _ (by decide)
  | one => exact eq _ (by decide)
  | more n a d =>
    have h : Stage1.FreelyEvolves Wave.tick (cross (depth j) q b) := LightDeflection.Dynamic.free _ _ _
    rw [forced h,forced c.free,a,d]

theorem CoreEdge.arrives (c : CoreEdge q b j) (n : ℕ) :
    Arrival q b n (nose j (n+1)) := by
  have h := incoming (cut:=depth j) c.free c.bath.free c.bath.axis n (nose j (n+1))
    (by rw [atDepth]; omega)
  rwa [c.glue] at h

theorem tipBack (j : CubicSite) (n : ℕ) : back (nose j (n+1)) = nose j n := by
  rw [nextNose]
  exact reverseSite (nose j n) 17

/-- The combined amplitude is nonzero on the leading ray although it
contracts geometrically. This does not bound the trailing disturbance. -/
theorem edgeTail (c : CoreEdge q b j) (n : ℕ) :
    Live (q (n+1)) (nose j n) ∧
    size (q (n+1)) (nose j n) ≤ (1/20:ℝ)^n * size (q 1) j := by
  induction n with
  | zero => exact ⟨c.live,by simp [nose]⟩
  | succ n ih =>
    have h := LightDeflection.Dynamic.transfer c.bath (c.arrives n)
    rw [tipBack] at h
    obtain ⟨a,t⟩ := h ih.1
    refine ⟨a,t.trans ?_⟩
    rw [pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left ih.2 (by norm_num)

theorem tipUncharged (c : CoreEdge q b j) (n : ℕ) :
    excess q b (n+1) (nose j (n+1)) = 0 := by
  let i := nose j (n+1)
  have sameOld : same (q (n+1)) (b (n+1)) i := by
    have h := (cone (cut:=depth j) c.free c.bath.free n i).2 (by unfold i; rw [atDepth]; omega)
    rwa [c.glue] at h
  have a := c.bath.axis (n+1) i
  have t := (c.arrives n).matter
  change charge _ _ i - charge _ _ i = 0
  change (q (n+2)).psi i 2 = (b (n+2)).psi i 2 at t
  simp [charge,LeanGauge.Matter.charge,LeanGauge.Matter.cross,asState,
    sameOld.1,Fin.sum_univ_succ,a.2.2.1,a.2.2.2,t]

theorem edgePositive (c : CoreEdge q b j) (n : ℕ) :
    0 < size (q (n+1)) (nose j n) := by
  rcases (edgeTail c n).1.signal with a|a
  · exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr a) (norm_nonneg _)
  · exact add_pos_of_nonneg_of_pos (norm_nonneg _) (norm_pos_iff.mpr a)

theorem edgeFades (c : CoreEdge q b j) :
    Summable (fun n => size (q (n+1)) (nose j n)) := by
  exact Summable.of_nonneg_of_le (fun n => (edgePositive c n).le)
    (fun n => (edgeTail c n).2) ((summable_geometric_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/20) (by norm_num)).mul_right _)

end LightDeflection.Matter
