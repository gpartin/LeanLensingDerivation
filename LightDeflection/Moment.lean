import LightDeflection.Survival
import LightDeflection.Surface
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology


def arm (b : ℤ) (i : CubicSite) := (lateral i:ℝ) - b
def moment (q : History) (b : ℤ) (D : Patch) (n : ℕ) :=
  ∑ i ∈ D, arm b i * motion q n 0 i
def localMoment (q : History) (b : ℤ) (D : Patch) (n : ℕ) :=
  ∑ i ∈ D, arm b i * localWork q n 0 i

/-- The midpoint of each crossing link, with factor two included. -/
def boundaryMoment (q : History) (b : ℤ) (D : Patch) (n : ℕ) :=
  ∑ p ∈ (D ×ˢ (Finset.univ : Finset C19Neighbor)).filter (fun p => nb p.1 p.2 ∉ D),
    (arm b p.1 + arm b (nb p.1 p.2)) * current q n 0 p.1 p.2

theorem armStep (b : ℤ) (i : CubicSite) (d : C19Neighbor) :
    sideways d = arm b i - arm b (nb i d) := by
  rw [arm,arm,lateralStep,skew,sideways]; push_cast; ring

theorem weightedInternal (q : History) (b : ℤ) (D : Patch) (n : ℕ) :
    ∑ p ∈ interior D, (arm b p.1 + arm b (nb p.1 p.2)) * current q n 0 p.1 p.2 = 0 := by
  let J := fun p : CubicSite × C19Neighbor =>
    (arm b p.1 + arm b (nb p.1 p.2)) * current q n 0 p.1 p.2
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
      simp [J,reverseLink,reverseSite,reverseCurrent,add_comm]
  exact eq_zero_of_neg_eq swap.symm

theorem weightedSurface (q : History) (b : ℤ) (D : Patch) (n : ℕ) :
    ∑ i ∈ D, ∑ d, (arm b i + arm b (nb i d)) * current q n 0 i d =
      boundaryMoment q b D n := by
  have t := Finset.sum_filter_add_sum_filter_not (D ×ˢ (Finset.univ : Finset C19Neighbor))
    (fun p => nb p.1 p.2 ∈ D) (fun p => (arm b p.1+arm b (nb p.1 p.2))*current q n 0 p.1 p.2)
  rw [show (∑ p ∈ (D ×ˢ (Finset.univ : Finset C19Neighbor)).filter (fun p => nb p.1 p.2 ∈ D),
      (arm b p.1+arm b (nb p.1 p.2))*current q n 0 p.1 p.2) = 0 from weightedInternal q b D n,
      zero_add,Finset.sum_product] at t
  exact t.symm

def exchange (q : History) (b : ℤ) (D : Patch) (n : ℕ) :=
  2 * localMoment q b D n + boundaryMoment q b D n

theorem momentStep {q : History} (hq : Stage1.FreelyEvolves Wave.tick q)
    (b : ℤ) (D : Patch) (n : ℕ) :
    (∑ i ∈ D, reading q n 0 i sideways) + exchange q b D n =
      2 * (moment q b D (n+1) - moment q b D n) := by
  rw [exchange,← weightedSurface,localMoment,moment,moment,← Finset.sum_sub_distrib,
      Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_sub,ledger hq n 0 i,reading,← add_assoc,add_right_comm,
    ← Finset.sum_add_distrib]
  have h : ∑ d, (sideways d * current q n 0 i d +
      (arm b i + arm b (nb i d)) * current q n 0 i d) =
      2*arm b i * ∑ d, current q n 0 i d := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [armStep b i d]
    ring
  rw [h]
  ring

theorem momentWindow {q : History} (hq : Stage1.FreelyEvolves Wave.tick q)
    (b : ℤ) (D : Patch) (N : ℕ) :
    window q D N 0 sideways + ∑ n ∈ Finset.range N, exchange q b D n =
      2*(moment q b D N - moment q b D 0) := by
  rw [window,← Finset.sum_add_distrib]
  simp_rw [momentStep hq b D]
  rw [← Finset.mul_sum,Finset.sum_range_sub]

end LightDeflection.Dynamic
