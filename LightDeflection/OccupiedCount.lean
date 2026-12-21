import LightDeflection.OccupiedPhases
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

open Polynomial

def pencil (a : ℂ) (D : ℂ) : Polynomial ℂ := C a * Polynomial.X^2 - C D * Polynomial.X + C (star a)
def characteristic (L : ℝ) : Polynomial ℂ :=
  pencil alpha (diagonalA dt radius0 pop0 L) *
  pencil beta (diagonalB dt radius0 pop0 L) - C ((coupling dt radius0 pop0 L)^2) * Polynomial.X^2

theorem quartic (L : ℝ) : (characteristic L).natDegree ≤ 4 := by
  unfold characteristic pencil
  compute_degree!

theorem nonzero (L : ℝ) : characteristic L ≠ 0 := by
  intro e
  have h := congrArg (Polynomial.eval 0) e
  obtain ⟨ua,ub,_⟩ := reference_rotors
  have a : alpha ≠ 0 := right_ne_zero_of_mul_eq_one ua
  have b : beta ≠ 0 := right_ne_zero_of_mul_eq_one ub
  simp [characteristic,pencil,a,b] at h

theorem rootCount (L : ℝ) : (characteristic L).roots.toFinset.card ≤ 4 :=
  (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (quartic L))

private theorem evalPencil (a : ℂ) (m L d x : ℝ)
    (ha : a + star a = 2-(dt:ℂ)^2*m) :
    (pencil a (2-(dt:ℂ)^2*(m+L*d:ℝ))).eval (circle x) =
      -((LeanMetric.shift a x - dt^2*L*d : ℝ):ℂ)*circle x := by
  simp only [pencil,eval_add,eval_sub,eval_mul,eval_C,eval_pow,eval_X]
  push_cast
  rw [← LeanMetric.carrier]
  have u := unit_circle x
  unfold unit at u
  linear_combination circle x*ha - star a*u

theorem root {L x : ℝ} (h : shell L x) :
    circle x ∈ (characteristic L).roots.toFinset := by
  rw [Multiset.mem_toFinset,Polynomial.mem_roots (nonzero L)]
  obtain ⟨_,_,_,_,_,_,a,b⟩ := reference_rotors
  change Polynomial.eval (circle x) _ = 0
  rw [characteristic,eval_sub,eval_mul,diagonalA,diagonalB,evalPencil _ _ _ _ _ a,
    evalPencil _ _ _ _ _ b,eval_mul,eval_C,eval_pow,eval_X]
  unfold shell det at h
  have e := congrArg Complex.ofReal h
  unfold coupling
  push_cast at e ⊢
  linear_combination circle x^2*e

theorem distinct {x y : ℝ} (l : -Real.pi < x) (lt : x < y) (r : y < Real.pi) :
    circle x ≠ circle y := by
  intro h
  have c := congrArg Complex.re h
  change Real.cos x = Real.cos y at c
  have s := congrArg Complex.im h
  change Real.sin x = Real.sin y at s
  by_cases h0 : 0 ≤ x
  · exact (Real.cos_lt_cos_of_nonneg_of_le_pi h0 r.le lt).ne c.symm
  by_cases h1 : y ≤ 0
  · have a := Real.cos_lt_cos_of_nonneg_of_le_pi (neg_nonneg.mpr h1)
      (show -x ≤ Real.pi by linarith) (neg_lt_neg lt)
    rw [Real.cos_neg,Real.cos_neg] at a
    exact a.ne c
  have a := Real.sin_pos_of_pos_of_lt_pi (show 0 < -x by linarith) (by linarith)
  rw [Real.sin_neg] at a
  linarith [Real.sin_pos_of_pos_of_lt_pi (show 0 < y by linarith) r]

/-- Exhausts even complex multipliers of the two-row recurrence. -/
theorem complete {L : ℝ} (lo : 0 < L) (hi : L ≤ 96) :
    ∃ a b c d, -Real.pi < a ∧ a < b ∧ b < 0 ∧ 0 < c ∧ c < d ∧ d < Real.pi/2 ∧
      seen L a ∧ seen L b ∧ seen L c ∧ seen L d ∧
      (characteristic L).roots.toFinset = {circle a,circle b,circle c,circle d} := by
  obtain ⟨a,b,c,d,l,ab,b0,c0,cd,r,p,q,u,v⟩ := four lo hi
  have bc := b0.trans c0
  have dp : d < Real.pi := by linarith [Real.pi_pos]
  have bp := bc.trans (cd.trans dp)
  have ac := ab.trans bc
  have h1 := distinct l ab bp
  have h2 := distinct l ac (cd.trans dp)
  have h3 := distinct l (ac.trans cd) dp
  have h4 := distinct (l.trans ab) bc (cd.trans dp)
  have h5 := distinct (l.trans ab) (bc.trans cd) dp
  have h6 := distinct (l.trans ac) cd dp
  refine ⟨a,b,c,d,l,ab,b0,c0,cd,r,p,q,u,v,?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨root p.1,root q.1,root u.1,root v.1⟩
  · apply (rootCount L).trans
    simp [Finset.card_insert_of_notMem,h1,h2,h3,h4,h5,h6]

end LightDeflection.Dynamic.Flyby.Modes
