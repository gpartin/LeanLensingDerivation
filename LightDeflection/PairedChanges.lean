import LightDeflection.FirstChange
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology


/-- These three terms refer to parts of the same update. -/
def chiPart (x y : Q) (i : CubicSite) :=
  (chiLoad y i - chiLoad x i) * dotR (x.chi i 0) (y.chi i 0) / 2
def psiPart (x y : Q) (i : CubicSite) :=
  (psiLoad y i - psiLoad x i) * dotR (x.psi i 0) (y.psi i 0) / 2
def areaPart (x y : Q) (i : CubicSite) := vary x y i - vary y x i

def layerSum (q : History) (j : CubicSite) (F : Q → Q → CubicSite → ℝ) (n : ℕ) :=
  ∑ i ∈ screen j, arm (lateral j) i * F (q (n+2)) (q (n+3)) i

theorem components (q : History) (j : CubicSite) (N : ℕ) :
    changeSum q j N = (∑ n ∈ Finset.range N, layerSum q j chiPart n) +
      (∑ n ∈ Finset.range N, layerSum q j psiPart n) +
      ∑ n ∈ Finset.range N, layerSum q j areaPart n := by
  simp only [changeSum,changingMoment,layerSum,pump,chiPart,psiPart,areaPart,mul_add,
    Finset.sum_add_distrib]

theorem firstAreaOnly {q : History} {j : CubicSite} {s : ℝ} {u : ℂ}
    (t : Starting q j s u) (hb : Bath (Stage2.history s)) :
    layerSum q j chiPart 0 = 0 ∧ layerSum q j psiPart 0 = 0 ∧
    changeSum q j 1 = layerSum q j areaPart 0 := by
  have a : layerSum q j chiPart 0 = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [chiPart,dotR,(silentEnd t hb hi).2.1]
  have b : layerSum q j psiPart 0 = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [psiPart,dotR,(silentEnd t hb hi).2.2.2.1]
  exact ⟨a,b,by rw [components,Finset.sum_range_one,Finset.sum_range_one,
    Finset.sum_range_one,a,b,zero_add,zero_add]⟩

/-- After the shared term (2,3), compare the two endpoints with
the same middle layer. The order inside the second pump matters. -/
def residual (q : History) (j : CubicSite) (k : ℕ) :=
  ∑ i ∈ screen j, arm (lateral j) i *
    (pump (q (2*k+3)) (q (2*k+4)) i - pump (q (2*k+5)) (q (2*k+4)) i)

theorem twoLayerReturn (q : History) (j : CubicSite) (k : ℕ)
    (h : q (2*k+3) = q (2*k+5)) : residual q j k = 0 := by
  simp [residual,h]

theorem pairIdentity (q : History) (j : CubicSite) (k : ℕ) :
    residual q j k = layerSum q j pump (2*k+1) + layerSum q j pump (2*k+2) := by
  rw [residual,layerSum,layerSum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have e (x y : Q) : pump y x i = -pump x y i := by
    rw [← driftChanges,← driftChanges,drift,drift]; ring
  rw [e (q (2*k+4)) (q (2*k+5)),sub_neg_eq_add,mul_add]

theorem increment (q : History) (j : CubicSite) (n : ℕ) :
    changeSum q j (n+1) = changeSum q j n + layerSum q j pump n := by
  rw [changeSum,changeSum,Finset.sum_range_succ]
  rfl

theorem accumulated (q : History) (j : CubicSite) (N : ℕ) :
    changeSum q j (2*N+1) = changeSum q j 1 + ∑ k ∈ Finset.range N, residual q j k := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,increment,increment,ih,Finset.sum_range_succ,pairIdentity]
    ring

theorem differenceSum (a : Launch) (e : ℝ) (j : CubicSite) {s : ℝ}
    (hb : Bath (Stage2.history s)) (N : ℕ) :
    let x := along a e j s
    let y := against a e j s
    changeSum x j (2*N+1) - changeSum y j (2*N+1) =
      ∑ k ∈ Finset.range N, (residual x j k - residual y j k) := by
  intro x y
  have first : changeSum x j 1 = changeSum y j 1 := sameInitialChange a e j hb
  rw [accumulated,accumulated,first,Finset.sum_sub_distrib]
  ring

end LightDeflection.Dynamic
