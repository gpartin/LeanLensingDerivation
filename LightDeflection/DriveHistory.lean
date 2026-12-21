import LightDeflection.ThirdDrive
import LightDeflection.Clearance
noncomputable section
namespace LightDeflection.Dynamic.Links
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Index zero is the third update, centered at layer 3. -/
def impulseAt (q : History) (j : CubicSite) (n : ℕ) :=
  project (drive (q (n+3))) (screen j) sideways

def mixedAt (q : History) (j : CubicSite) (n : ℕ) :=
  project (areaNow (q (n+2)) (q (n+3))) (screen j) sideways

def directAt (q : History) (j : CubicSite) (n : ℕ) :=
  halfScreen q (screen j) sideways (n+2)

variable {q : History} (h : Stage1.FreelyEvolves Wave.tick q) (j : CubicSite)
include h

theorem impulseStep (n : ℕ) :
    directAt q j (n+1) = directAt q j n + impulseAt q j n := by
  simp only [directAt,halfScreen,halfRead,show n+1+2 = n+2+1 by rfl,advanceHalf h (n+2),
    mul_add,Finset.sum_add_distrib,impulseAt,project]

theorem readingStep (n : ℕ) :
    Screen.late q j n = 2 * directAt q j n + impulseAt q j n + mixedAt q j n := by
  simp only [Screen.late,Screen.tickSide,reading,updateLink h (n+2),mul_add,
    directAt,halfScreen,halfRead,impulseAt,mixedAt,project,Finset.mul_sum,
    Finset.sum_add_distrib,mul_left_comm (sideways _) (2:ℝ)]

theorem thirdWindow :
    window q (screen j) 3 0 sideways =
      earlyTurn q j + (2 * directAt q j 0 + impulseAt q j 0 + mixedAt q j 0) := by
  have u := Screen.through q j 1
  rw [Finset.sum_range_one,readingStep h] at u
  exact u

theorem collected (N : ℕ) :
    (∑ n ∈ Finset.range N, impulseAt q j n) = directAt q j N - directAt q j 0 := by
  have t (n) : impulseAt q j n = directAt q j (n+1) - directAt q j n := by
    rw [impulseStep h]; abel
  simp_rw [t,Finset.sum_range_sub]

omit h in
private theorem dotGone (x y : ℕ → ℂ) (a : Tendsto x atTop (𝓝 0))
    (b : Tendsto y atTop (𝓝 0)) :
    Tendsto (fun n => dotR (x n) (y (n+1))) atTop (𝓝 0) := by
  have l := a.mul ((tendsto_add_atTop_iff_nat 1).mpr b).star
  simpa [dotR,Function.comp_def] using (Complex.continuous_re.tendsto _).comp l

attribute [local irreducible] screen expand window earlyTurn

omit h in
theorem directGone
    (fade : ∀ i ∈ expand (screen j), Tendsto (fun n => (q n).chi i 0) atTop (𝓝 0)) :
    Tendsto (directAt q j) atTop (𝓝 0) := by
  have a (i) (hi : i ∈ screen j) (d : C19Neighbor) :
      Tendsto (fun n => sideways d * halfLink q n i d) atTop (𝓝 0) := by
    have u := fade i (by rw [expand]; exact Finset.mem_union_left _ hi)
    have v := fade (nb i d) (by rw [expand]; exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i,hi,Finset.mem_image.mpr ⟨d,Finset.mem_univ _,rfl⟩⟩))
    have k := ((((dotGone _ _ v u).sub (dotGone _ _ u v)).const_mul
      (c19Weight d)).div_const 2).const_mul (sideways d)
    simpa [halfLink] using k
  have b : Tendsto (halfScreen q (screen j) sideways) atTop (𝓝 0) := by
    simpa [halfScreen,halfRead] using! tendsto_finsetSum (screen j) (fun i hi =>
      tendsto_finsetSum Finset.univ (fun d _ => a i hi d))
  exact (tendsto_add_atTop_iff_nat 2).mpr b

/-- Under local χ decay the total projected change must be outward by
precisely the magnitude of the initial inward half-screen. -/
theorem forcedTotal
    (fade : ∀ i ∈ expand (screen j), Tendsto (fun n => (q n).chi i 0) atTop (𝓝 0)) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, impulseAt q j n) atTop
      (𝓝 (-directAt q j 0)) := by
  have k := (directGone j fade).sub_const (directAt q j 0)
  rw [zero_sub] at k
  exact k.congr' (Eventually.of_forall fun n => (collected h j n).symm)

theorem weightedWindow (N : ℕ) :
    window q (screen j) (N+2) 0 sideways = earlyTurn q j + 2*N*directAt q j N +
      ∑ n ∈ Finset.range N, (mixedAt q j n - (2*(n:ℝ)+1)*impulseAt q j n) := by
  rw [Screen.through]
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,← add_assoc,ih,
      readingStep h,impulseStep h]
    push_cast
    ring

end LightDeflection.Dynamic.Links
