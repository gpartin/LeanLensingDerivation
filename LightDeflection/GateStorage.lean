import LightDeflection.WeakResponse
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

def storedLink (q : History) (n : ℕ) : Bond := fun i d =>
  c19Weight d * Carrier.linkEnergy (Carrier.amp q n i) (Carrier.amp q (n+1) i)
    (Carrier.amp q n (nb i d)) (Carrier.amp q (n+1) (nb i d))

theorem storedReverse (q : History) (n : ℕ) : evenBond (storedLink q n) := by
  intro i d
  rw [storedLink,storedLink,weightBack,reverseSite,Carrier.linkEnergy,Carrier.linkEnergy]
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  ring

theorem storedNonneg (q : History) (n : ℕ) (i : CubicSite) (d : C19Neighbor) :
    0 ≤ storedLink q n i d := mul_nonneg (wPos d).le (linkPositive ..)

theorem linksBelow (q : History) (n : ℕ) (i : CubicSite) :
    ∑ d, storedLink q n i d ≤ Carrier.energy q n i :=
  le_add_of_nonneg_left (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))

theorem oneLinkBelow (q : History) (n : ℕ) (i : CubicSite) (d : C19Neighbor) :
    storedLink q n i d ≤ Carrier.energy q n i :=
  (Finset.single_le_sum (f:=storedLink q n i) (fun e _ => storedNonneg _ _ _ e)
    (Finset.mem_univ d)).trans (linksBelow q n i)

theorem reverseWhole (D : Patch) (f : Bond) (z : ∀ i d, nb i d ∉ D → f i d = 0)
    (y : ∀ i d, i ∉ D → f i d = 0) :
    (∑ i ∈ D, ∑ d, f i d) = ∑ i ∈ D, ∑ d, f (nb i d) (c19Reverse d) := by
  have swap : ∑ p ∈ interior D, f p.1 p.2 =
      ∑ p ∈ interior D, f (nb p.1 p.2) (c19Reverse p.2) := by
    have closed (p) (h : p ∈ interior D) : reverseLink p ∈ interior D := by
      simp [interior,reverseLink,reverseSite] at h ⊢
      exact h.symm
    apply Finset.sum_bij (fun p _ => reverseLink p)
    · exact closed
    · exact fun p _ q _ e => Function.Involutive.injective undoLink e
    · exact fun p hp => ⟨_,closed p hp,undoLink p⟩
    · intro p _
      exact congrArg (fun t => f t.1 t.2) (undoLink p).symm
  rw [interior,Finset.sum_filter,Finset.sum_filter,Finset.sum_product,Finset.sum_product] at swap
  have eq (i d) : (if nb i d ∈ D then f i d else 0) = f i d := by
    split
    · rfl
    next h => exact (z i d h).symm
  have er (i d) : (if nb i d ∈ D then f (nb i d) (c19Reverse d) else 0) =
      f (nb i d) (c19Reverse d) := by
    split
    · rfl
    next h => exact (y _ _ h).symm
  simpa only [eq,er] using swap

variable (j : CubicSite) (s : ℝ) (n : ℕ)

theorem storedOff {i : CubicSite} (hi : i ∉ cloud j n) (d : C19Neighbor) :
    storedLink (lit (setup j) s) n i d = 0 := by
  refine le_antisymm ((oneLinkBelow _ _ _ _).trans ?_) (storedNonneg ..)
  exact (Carrier.offEnergy (setup j) s (N:=n) hi).le

def gateCost (t : ℤ) :=
  ∑ i ∈ cloud j n, ∑ d, if t ≤ depth i ∧ depth (nb i d) < t then
    storedLink (lit (setup j) s) n i d else 0

def stripEnergy (l t : ℤ) :=
  ∑ i ∈ strip (cloud j n) l t, Carrier.energy (lit (setup j) s) n i

theorem gateBound {l t : ℤ} (gap : l+2 ≤ t) :
    gateCost j s n t ≤ stripEnergy j s n l t := by
  let q := lit (setup j) s
  let f : Bond := fun i d =>
    if t ≤ depth i ∧ depth (nb i d) < t then storedLink q n i d else 0
  have y (i d) (hi : i ∉ cloud j n) : f i d = 0 := by simp [f,q,storedOff j s n hi]
  have z (i d) (hi : nb i d ∉ cloud j n) : f i d = 0 := by
    have h : storedLink q n i d = 0 := (storedReverse q n i d).symm.trans (storedOff j s n hi _)
    simp [f,h]
  change (∑ i ∈ cloud j n, ∑ d, f i d) ≤ _
  rw [reverseWhole _ f z y,stripEnergy,strip,Finset.sum_filter]
  apply Finset.sum_le_sum
  intro i _
  by_cases a : l ≤ depth i ∧ depth i < t
  · rw [ite_eq_left a]
    apply le_trans _ (linksBelow q n i)
    apply Finset.sum_le_sum
    intro d _
    simp only [f,storedReverse q n i d]
    split
    · exact le_rfl
    · exact storedNonneg ..
  · rw [ite_eq_right a]
    apply Finset.sum_nonpos
    intro d _
    have h : ¬ (t ≤ depth (nb i d) ∧ depth (nb (nb i d) (c19Reverse d)) < t) := by
      rw [reverseSite,stepDepth]
      have := (LightDeflection.Dynamic.bounds d).2.1
      omega
    simp [f,h]

end LightDeflection.Dynamic.Flyby.Modes
