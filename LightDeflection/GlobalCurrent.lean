import LightDeflection.GlobalImpulse
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

theorem fullShift (g : CubicSite → ℝ) (A R : Patch)
    (off : ∀ i, i ∉ A → g i = 0) (sub : expand A ⊆ R) (d : C19Neighbor) :
    (∑ i ∈ R, g (nb i d)) = ∑ i ∈ R, g i := by
  let H := A.image (fun k => nb k (c19Reverse d))
  have inc : H ⊆ R := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
    exact sub (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨k,hk,Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩))
  have backStep' (k) : nb (nb k (c19Reverse d)) d = k := by
    have a : c19Reverse (c19Reverse d) = d := (show ∀ v, c19Reverse (c19Reverse v) = v by decide) d
    simpa only [a] using reverseSite k (c19Reverse d)
  have inj : Function.Injective (fun k => nb k (c19Reverse d)) :=
    Function.LeftInverse.injective (g:=fun i => nb i d) backStep'
  have ia : A ⊆ R := Finset.Subset.trans Finset.subset_union_left sub
  rw [← Finset.sum_subset ia (f:=g) (fun i _ hi => off i hi),
    ← Finset.sum_subset inc (f:=fun i => g (nb i d)) ?_]
  · rw [Finset.sum_image inj.injOn]
    exact Finset.sum_congr rfl fun k _ => congrArg g (backStep' k)
  · intro i _ hi
    exact off _ (fun x => hi (Finset.mem_image.mpr ⟨_,x,reverseSite i d⟩))

variable (j : CubicSite) (s : ℝ) (a : Axis)

def halfMotion (x y : Layer) (i : CubicSite) (d : C19Neighbor) :=
  -(a d * (c19Weight d * imbalance (x i) (y i) (x (nb i d)) (y (nb i d))))/2

theorem fullHalf (n m : ℕ) (le : n ≤ m) :
    (∑ i ∈ cloud j m, ∑ d, halfMotion a (launchField j s n) (launchField j s (n+1)) i d) =
      momentum j s a n := by
  let x := launchField j s n
  let y := launchField j s (n+1)
  let g := fun i => (Complex.normSq (y i) - Complex.normSq (x i))/2
  have off (i) (hi : i ∉ reach (tandem j) n) : g i = 0 := by
    have a := Carrier.silent (setup j) s (N:=n) hi n le_rfl
    simp [g,x,y,launchField,a.1,a.2]
  have sub : expand (reach (tandem j) n) ⊆ reach (tandem j) (m+1) :=
    reachMono _ (show n+1 ≤ m+1 by omega)
  rw [extendMomentum j s a n m le,projection,Finset.sum_comm,Finset.sum_comm (s:=cloud j m)]
  apply Finset.sum_congr rfl
  intro d _
  have z : (∑ i ∈ cloud j m, beamWeight a d * (g (nb i d) - g i)) = 0 := by
    rw [← Finset.mul_sum,Finset.sum_sub_distrib,fullShift g _ (cloud j m) off sub,sub_self,mul_zero]
  conv_rhs => rw [← sub_zero (∑ i ∈ cloud j m, beamWeight a d *
    bracket (launchField j s n) (launchField j s (n+1)) i d),← z]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [halfMotion,imbalance,beamWeight,bracket,g,x,y,dotR,Complex.normSq_apply,Complex.mul_re]
  ring

theorem integratedCurrent (n : ℕ) :
    (∑ i ∈ cloud j (n+1), ∑ d, -(a d * Carrier.flow (lit (setup j) s) n i d)/2) =
      momentum j s a n + momentum j s a (n+1) := by
  rw [← fullHalf j s a n (n+1) (by omega),← fullHalf j s a (n+1) (n+1) le_rfl,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  simp only [Carrier.flow,squareCurrent,halfMotion,launchField]
  ring

end LightDeflection.Dynamic.Flyby.Modes
