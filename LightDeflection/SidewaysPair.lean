import LightDeflection.SliceCancellation
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

abbrev Layer := CubicSite → ℂ

def bracket (x y : Layer) (i : CubicSite) (d : C19Neighbor) :=
  dotR (x i) (y (nb i d)) - dotR (y i) (x (nb i d))

def pairing (D : Patch) (x y : Layer) :=
  ∑ i ∈ D, ∑ d, signedWeight d * bracket x y i d

variable (j : CubicSite) (s : ℝ)

def sidewaysPair (n : ℕ) :=
  pairing (slab j n) (launchField j s n) (launchField j s (n+1))

theorem widerPair (n m : ℕ) (le : n ≤ m) :
    sidewaysPair j s n = pairing (slab j m) (launchField j s n) (launchField j s (n+1)) := by
  have sub := reachMono (tandem j) (show n+1 ≤ m+1 by omega)
  have inc : slab j n ⊆ slab j m := by
    intro i hi
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨sub a,b⟩
  apply Finset.sum_subset inc
  intro i hi han
  have off : i ∉ reach (tandem j) (n+1) :=
    fun x => han (Finset.mem_filter.mpr ⟨x,(Finset.mem_filter.mp hi).2⟩)
  have a := Carrier.silent (setup j) s (N:=n+1) off n (by omega)
  simp [bracket,launchField,a.1,a.2,dotR]

def halfSlice (x y : Layer) (i : CubicSite) (d : C19Neighbor) :=
  -(sideways d * (c19Weight d * imbalance (x i) (y i) (x (nb i d)) (y (nb i d))))/2

theorem halfEq (n m : ℕ) (le : n ≤ m) :
    (∑ i ∈ slab j m, ∑ d, halfSlice (launchField j s n) (launchField j s (n+1)) i d) =
      sidewaysPair j s n := by
  let x := launchField j s n
  let y := launchField j s (n+1)
  let g := fun i => (Complex.normSq (y i) - Complex.normSq (x i))/2
  have off (i) (hi : i ∉ reach (tandem j) n) : g i = 0 := by
    have a := Carrier.silent (setup j) s (N:=n) hi n le_rfl
    simp [g,x,y,launchField,a.1,a.2]
  have sub : expand (reach (tandem j) n) ⊆ reach (tandem j) (m+1) :=
    reachMono _ (show n+1 ≤ m+1 by omega)
  have z := potentialCancel g _ _ off sub
  rw [widerPair j s n m le,pairing,← sub_zero (∑ i ∈ slab j m,
    ∑ d, signedWeight d * bracket (launchField j s n) (launchField j s (n+1)) i d),← z]
  simp only [slab,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro d _
  simp [halfSlice,imbalance,signedWeight,bracket,g,x,y,dotR,Complex.normSq_apply,Complex.mul_re]
  ring

theorem transportPair (n : ℕ) :
    inwardTransport j s (n+1) - inwardTransport j s n =
      sidewaysPair j s n + sidewaysPair j s (n+1) := by
  have sub := reachMono (tandem j) (show n+1 ≤ n+2 by omega)
  have e : inwardTransport j s n = ∑ i ∈ slab j (n+1), -drift j s n i := by
    have inc : slab j n ⊆ slab j (n+1) := by
      intro i hi
      obtain ⟨a,b⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨sub a,b⟩
    apply Finset.sum_subset inc
    intro i hi hn
    have a : i ∉ reach (tandem j) (n+1) :=
      fun x => hn (Finset.mem_filter.mpr ⟨x,(Finset.mem_filter.mp hi).2⟩)
    have off (d) : Carrier.across (setup j) s n i d = 0 :=
      Finset.sum_eq_zero fun k hk => Carrier.offFlow (setup j) s a (Finset.mem_range.mp hk) d
    simp [drift,off]
  rw [e,inwardTransport,← halfEq j s n (n+1) (by omega),
    ← halfEq j s (n+1) (n+1) le_rfl,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [drift,Finset.sum_div,← Finset.sum_neg_distrib,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  simp only [Carrier.across,Finset.sum_range_succ,Carrier.flow,squareCurrent,halfSlice,launchField]
  ring

theorem pairChange (n : ℕ) :
    sidewaysPair j s (n+1) - sidewaysPair j s n =
      pairing (slab j (n+1)) (launchField j s (n+1)) (increment j s n) := by
  rw [widerPair j s n (n+1) (by omega),sidewaysPair,pairing,pairing,pairing]
  simp only [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro d _
  simp [bracket,nativeStep,dotR,Complex.mul_re]
  ring

end LightDeflection.Dynamic.Flyby.Modes
