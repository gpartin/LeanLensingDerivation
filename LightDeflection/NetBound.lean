import LightDeflection.WorkDifference
import LightDeflection.InteractionBound
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable {q : History} {j : CubicSite} {s : ℝ} {u : ℂ}

def lateSum (f : ℕ → ℝ) (N : ℕ) := ∑ n ∈ Finset.range N, f (n+2)

theorem windowLate (q : History) (j : CubicSite) (N : ℕ) :
    window q (screen j) (N+2) 0 sideways = earlyTurn q j +
      lateSum (fun n => ∑ i ∈ screen j, reading q n 0 i sideways) N := by
  rw [window,earlyTurn,window,lateSum,Nat.add_comm N,Finset.sum_range_add]
  simp only [Nat.add_comm 2]

def balanced (r : History) (j : CubicSite) :=
  ∀ N, window r (screen j) N 0 sideways = 0

theorem referenceBalanced (a : Launch) (e : ℝ) (j : CubicSite) :
    balanced (along a e j 0) j := by
  intro n
  rw [along,runHead,← transverseOnly]
  exact noBias a e (depth j) (Or.inr rfl) (tandemSymmetry j) (mirrorScreen j) n 0

def responseTotal (q r : History) (j : CubicSite) :=
  lateSum (responseAt q r (screen j) sideways)
def errorTotal (q r : History) (j : CubicSite) :=
  lateSum (errorAt q r (screen j) sideways)

theorem totalError (q : History) {r : History} (hr : balanced r j) (N : ℕ) :
    |window q (screen j) (N+2) 0 sideways - earlyTurn q j - responseTotal q r j N| ≤
    errorTotal q r j N := by
  have zero := windowLate r j N
  rw [hr,earlyTurn,hr,zero_add] at zero
  rw [windowLate,add_sub_cancel_left,← sub_zero
    (lateSum (fun n => ∑ i ∈ screen j, reading q n 0 i sideways) N),zero]
  unfold responseTotal errorTotal lateSum
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun n _ => stepError q r (screen j) sideways (n+2))

/-- Subtract only the two known endpoint terms at a finite cutoff. -/
def netWork (q : History) (j : CubicSite) (N : ℕ) :=
  reduced q j N - 2 * (balanceMoment q (lateral j) (screen j) (N+2) - selfMoment q j (N+2))

theorem netIdentity (t : Starting q j s u) (hb : Bath (Stage2.history s)) (N : ℕ) :
    netWork q j N = threshold q j - window q (screen j) (N+2) 0 sideways := by
  rw [netWork,clearingLaw t hb,reducedFinite t hb]
  ring

theorem netBound (t : Starting q j s u) (hb : Bath (Stage2.history s))
    {r : History} (hr : balanced r j) (N : ℕ) :
    |netWork q j N - (threshold q j - earlyTurn q j - responseTotal q r j N)| ≤
      errorTotal q r j N := by
  rw [netIdentity t hb,← abs_neg]
  convert totalError q hr N using 2
  ring

end LightDeflection.Dynamic
