import LightDeflection.Meter
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Every edge in this set is counted from both endpoints. -/
def interior (D : Patch) :=
  (D ×ˢ (Finset.univ : Finset C19Neighbor)).filter fun p => nb p.1 p.2 ∈ D

def reverseLink (p : CubicSite × C19Neighbor) :=
  (nb p.1 p.2,c19Reverse p.2)

theorem undoLink (p : CubicSite × C19Neighbor) : reverseLink (reverseLink p) = p := by
  have h (d : C19Neighbor) : c19Reverse (c19Reverse d) = d := by revert d; decide
  simp [reverseLink,reverseSite,h]

theorem internalCancel (q : History) (n : ℕ) (k : Fin 3) (D : Patch) :
    ∑ p ∈ interior D, current q n k p.1 p.2 = 0 := by
  let J := fun p : CubicSite × C19Neighbor => current q n k p.1 p.2
  have closed (p) (h : p ∈ interior D) : reverseLink p ∈ interior D := by
    simp [interior,reverseLink,reverseSite] at h ⊢
    exact h.symm
  have swap : ∑ p ∈ interior D, J p = -∑ p ∈ interior D, J p := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_bij (fun p _ => reverseLink p)
    · exact closed
    · exact fun p _ r _ e => Function.Involutive.injective undoLink e
    · exact fun p hp => ⟨_,closed p hp,undoLink p⟩
    · intro p _
      simp [J,reverseLink,reverseCurrent]
  exact eq_zero_of_neg_eq swap.symm

/-- Signed work entering a finite volume from its exterior. -/
def influx (q : History) (n : ℕ) (k : Fin 3) (D : Patch) :=
  ∑ p ∈ (D ×ˢ (Finset.univ : Finset C19Neighbor)).filter (fun p => nb p.1 p.2 ∉ D),
    current q n k p.1 p.2

theorem surface (q : History) (n : ℕ) (k : Fin 3) (D : Patch) :
    ∑ i ∈ D, ∑ d, current q n k i d = influx q n k D := by
  have t := Finset.sum_filter_add_sum_filter_not (D ×ˢ (Finset.univ : Finset C19Neighbor))
    (fun p => nb p.1 p.2 ∈ D) (fun p => current q n k p.1 p.2)
  rw [show (∑ p ∈ (D ×ˢ (Finset.univ : Finset C19Neighbor)).filter (fun p => nb p.1 p.2 ∈ D),
    current q n k p.1 p.2) = 0 from internalCancel q n k D,zero_add,Finset.sum_product] at t
  exact t.symm

theorem volumeBudget {q : History} (h : Stage1.FreelyEvolves Wave.tick q)
    (N : ℕ) (D : Patch) :
    ∑ i ∈ D, (Stage2.nativeEnergy (q N) (q (N+1)) i - Stage2.nativeEnergy (q 0) (q 1) i) =
    ∑ n ∈ Finset.range N, ((∑ i ∈ D, remainder q n i) + ∑ k, influx q n k D) := by
  simp_rw [budget h N]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_add_distrib,Finset.sum_comm (s:=D) (t:=Finset.univ)]
  simp_rw [surface]

end LightDeflection.Dynamic
