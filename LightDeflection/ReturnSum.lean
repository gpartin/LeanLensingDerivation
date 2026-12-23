import LightDeflection.ReturnOrbit
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology


theorem pumpSwap (x y : Q) (i : CubicSite) : pump y x i = -pump x y i := by
  rw [← driftChanges,← driftChanges,drift,drift]; ring

theorem pumpSame (x : Q) (i : CubicSite) : pump x x i = 0 := by
  rw [← driftChanges,drift,sub_self]

theorem oscillatorWork (p i : CubicSite) (a b : ℝ) :
    pump (oscillator p a) (oscillator p b) i =
      if i = p then (b^2-a^2)*(a*b)/2 else 0 := by
  have z (t : ℝ) (site : CubicSite) (k : Fin 3) : W (oscillator p t) site k = 0 :=
    congrFun (congrFun (oscillatorArea p t) site) k
  unfold pump vary changeLink
  simp only [z]
  by_cases h : i = p
  · subst i
    simp [dotR,oscillator,psiLoad,density,Complex.normSq_apply,Fin.sum_univ_three]
    ring_nf
    simp
  · simp [dotR,oscillator,h]

theorem noCurrent (p : CubicSite) (a b : ℝ) (n : ℕ) (i : CubicSite) (d : C19Neighbor) :
    current (triple p a b) n 0 i d = 0 := by
  have z (site : CubicSite) : W (triple p a b (n+1)) site = 0 :=
    congrFun (oscillatorArea _ _) site
  simp only [current,feed,pullC,pullP]
  rw [z i, z (nb i d)]
  simp [triple,oscillator,adj_formula,dotR]

theorem returnSum {p j : CubicSite} (hp : p ∈ screen j) (a b : ℝ) (N : ℕ) :
    changeSum (triple p a b) j (3*N) = 0 ∧
    changeSum (triple p a b) j (3*N+2) = arm (lateral j) p * ((b^2-a^2)*(a*b)/2) := by
  let f (n) := changingMoment (triple p a b) (lateral j) (screen j) (n+2)
  have z (n) : f (3*n) = 0 := by
    have h : triple p a b (3*n+2) = triple p a b (3*n+2+1) := by
      unfold triple; split_ifs <;> first | omega | rfl
    simp only [f,changingMoment,h,pumpSame,mul_zero,Finset.sum_const_zero]
  have pos (n) : f (3*n+1) = arm (lateral j) p * ((b^2-a^2)*(a*b)/2) := by
    have x : triple p a b (3*n+1+2) = oscillator p a := by
      rw [triple,ite_eq_right (by omega)]
    have y : triple p a b (3*n+1+2+1) = oscillator p b := by
      rw [triple,ite_eq_left (by omega)]
    simp [f,changingMoment,x,y,oscillatorWork,Finset.sum_ite_eq',hp]
  have neg (n) : f (3*n+2) = -f (3*n+1) := by
    have h : triple p a b (3*n+2+2+1) = triple p a b (3*n+1+2) := by
      unfold triple; split_ifs <;> first | omega | rfl
    unfold f changingMoment
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [h,pumpSwap,mul_neg]
  have u (n) : (∑ k ∈ Finset.range (3*n), f k) = 0 := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,
        ih,z,neg]; ring
  refine ⟨u N,?_⟩
  change (∑ k ∈ Finset.range (3*N+2), f k) = _
  rw [Finset.sum_range_succ,Finset.sum_range_succ,u,z,pos,zero_add,zero_add]

end LightDeflection.Dynamic
