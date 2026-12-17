import LightDeflection.Downstream
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Positive amount of sideways first variation that later samples need
to cancel before they can reverse the sign. -/
def margin (a : Launch) (j : CubicSite) := -(unitScale a * lateralRate j)
def later (T : ℝ → ℕ → ℝ) :=
  ∑' n : ℕ, deriv (fun s => sample T s (n+2)) 0

theorem marginPos (a : Launch) {j : CubicSite} (hj : 2 ≤ lateral j) : 0 < margin a j :=
  neg_pos.mpr (mul_neg_of_pos_of_neg (unitPos a) (inwardRate hj))

def trial (a : Launch) (e : ℝ) (A : Patch) (j : CubicSite) (symm : reflected (lateral j) A = A) :
    Experiment := ⟨a,e,A,depth j,screen j,lateral j,mirrorScreen j,symm⟩

private theorem splitLate {T : ℝ → ℕ → ℝ} (zero : ∀ s, T s 0 = 0)
    (smooth : ∀ n, DifferentiableAt ℝ (fun s => T s n) 0)
    (hs : Summable (fun n => deriv (fun s => sample T s n) 0)) :
    sensitivitySum T = deriv (fun s => T s 2) 0 + later T := by
  have h (n : ℕ) : deriv (fun s => sample T s n) 0 =
      deriv (fun s => T s (n+1)) 0 - deriv (fun s => T s n) 0 :=
    ((smooth (n+1)).hasDerivAt.sub (smooth n).hasDerivAt).deriv
  unfold sensitivitySum
  rw [← hs.sum_add_tsum_nat_add 2]
  have eq : (∑ n ∈ Finset.range 2, deriv (fun s => sample T s n) 0) =
      deriv (fun s => T s 2) 0 := by
    simp_rw [h]
    rw [Finset.sum_range_sub (fun n => deriv (fun s => T s n) 0)]
    simp only [zero,deriv_const,sub_zero]
  rw [eq]
  rfl

set_option maxHeartbeats 900000 in
theorem lateCriterion (a : Launch) (e : ℝ) {A : Patch} {j : CubicSite}
    (h : isolated A j) (hj : 2 ≤ lateral j)
    (symm : reflected (lateral j) A = A) {B C : ℕ → ℝ}
    (hb : Tail (recordAt (trial a e A j symm) 0 sideways) B)
    (hc : Tail (recordAt (trial a e A j symm) 0 forward) C)
    (pos : 0 < collected (recordAt (trial a e A j symm) 0 forward) 0) :
    let x := trial a e A j symm
    let T := recordAt x 0 sideways
    0 < margin a j ∧
    (deriv (ratio x 0) 0 < 0 ↔ later T < margin a j) ∧
    |later T| ≤ ∑' n, B (n+2) := by
  intro x T
  have z (s : ℝ) : T s 0 = 0 := by simp [T,recordAt,contrast,window]
  have f (n) : DifferentiableAt ℝ (fun s => T s n) 0 :=
    contrastSmooth x.a x.e x.A x.c x.D n 0 sideways
  have eq := splitLate z f (longWindow x 0 sideways hb).2.2
  have d : deriv (fun s => T s 2) 0 = unitScale a * lateralRate j := (sideDerivative a e h hj).deriv
  refine ⟨marginPos a hj,?_,?_⟩
  · apply (completeResponse x 0 hb hc pos).2.trans
    change sensitivitySum T < 0 ↔ _
    rw [eq,d,margin]
    constructor <;> intro hh <;> linarith
  · have b : |sensitivitySum T - deriv (fun s => T s 2) 0| ≤ ∑' n, B (n+2) :=
      remainingBound x 0 2 hb
    rwa [eq,add_sub_cancel_left] at b

end LightDeflection.Dynamic
