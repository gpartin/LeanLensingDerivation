import LightDeflection.Routes
import LightDeflection.LinkAlgebra
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

def isolated (A : Patch) (j : CubicSite) :=
  j ∈ A ∧ ∀ l ∈ A, l ≠ j → depth l ≤ depth j-2

def headAmp (a : Launch) (e : ℝ) (j : CubicSite) := gain*(beam a e 1).chi j 0

theorem litHead (a : Launch) (e : ℝ) (j : CubicSite) : headAmp a e j ≠ 0 := by
  apply mul_ne_zero gainNe
  intro z
  have eq := (launchData a e j).1
  rw [z,map_zero] at eq
  exact pow_ne_zero 2 a.lit eq.symm

structure Starting (q : History) (j : CubicSite) (s : ℝ) (u : ℂ) : Prop where
  free : Stage1.FreelyEvolves Wave.tick q
  prev : ∀ i, depth j < depth i → same (q 0) (Stage2.history s 0) i
  now : ∀ i, depth j < depth i → same (q 1) (Stage2.history s 1) i
  flat : W (q 1) = 0
  spot : ∀ i, depth j-1 ≤ depth i → (q 1).chi i 0 = if i = j then u else 0

theorem initial (a : Launch) (e : ℝ) {A : Patch} {j : CubicSite} (h : isolated A j) (s : ℝ) :
    Starting (packet a e A (depth j) s) j s ((beam a e 1).chi j 0) := by
  refine ⟨launched _ _ _ _ _,?_,?_,?_,?_⟩
  · intro i hi
    simp [same,packet,cross,Stage1.InfiniteDynamics.evolve,join,not_le.mpr hi]
  · intro i hi
    simp [same,packet,cross,Stage1.InfiniteDynamics.evolve,join,not_le.mpr hi]
  · funext i
    by_cases hi : depth i ≤ depth j
    · funext k; fin_cases k <;> simp [wedge,packet,cross,source,
      Stage1.InfiniteDynamics.evolve,join,prepared,hi]
    · simpa [W, Stage1.InfiniteDynamics.W,packet,cross,Stage1.InfiniteDynamics.evolve,join,
      hi] using axialArea (gravityAxial s 1 i)
  · intro i hi
    by_cases ij : i = j
    · subst i
      simp [packet,cross,Stage1.InfiniteDynamics.evolve,join,source,prepared,h.1]
    · have na : i ∉ A := fun h' => by have := h.2 i h' ij; omega
      by_cases l : depth i ≤ depth j
      · simp [packet,cross,Stage1.InfiniteDynamics.evolve,join,l,source,prepared,na,ij,vacuum]
      · simpa [packet,cross,Stage1.InfiniteDynamics.evolve,join,l,ij] using (gravityAxial s 1 i).1

variable {q : History} {j : CubicSite} {s : ℝ} {u : ℂ}

theorem toAxial {x y : Q} {i : CubicSite} (h : same x y i) (a : axial y i) :
    axial x i := by rwa [axial,h.1,h.2]

theorem firstMatter (t : Starting q j s u) (hb : Bath (Stage2.history s))
    (l : CubicSite) (hl : depth j < depth l) :
    (q 2).psi l = (Stage2.history s 2).psi l := by
  have z : W (Stage2.history s 1) = 0 := funext fun i => axialArea (hb.axis 1 i)
  rw [forced t.free 0,forced hb.free 0]
  simp only [advance_formula,t.flat,z,(t.prev l hl).1,(t.now l hl).1,(t.now l hl).2]

theorem firstField (t : Starting q j s u) (l : CubicSite) (hl : depth j < depth l) :
    (q 2).chi l 0 = gain * ∑ v : C19Neighbor, (c19Weight v:ℂ)*
      (if nb l v = j then u else 0) := by
  have old := toAxial (t.prev l hl) (gravityAxial s 0 l)
  have now := toAxial (t.now l hl) (gravityAxial s 1 l)
  have eq := (forceAtRest t.free 0 l old now).1
  change (q 2).chi l 0 - (q 0).chi l 0 = _ at eq
  rw [old.1,sub_zero] at eq
  rw [eq]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  have b : depth j - 1 ≤ depth (nb l d) := by rw [stepDepth]; have := (bounds d).1; omega
  have flat : W (q 1) (nb l d) = 0 := congrFun t.flat _
  rw [pullC, flat]
  simp [adj_formula,t.spot _ b]

theorem atNeighbor (t : Starting q j s u) (d : C19Neighbor) (hd : 0 < rise d) :
    (q 2).chi (nb j d) 0 = (c19Weight d:ℂ)*(gain*u) := by
  have hi : depth j < depth (nb j d) := by rw [stepDepth,← rise]; omega
  rw [firstField t _ hi,Finset.sum_eq_single (c19Reverse d)]
  · rw [reverseSite,weightBack,ite_eq_left (show j = j from rfl)]
    ring
  · intro v _ hv
    have e : nb (nb j d) v ≠ j := fun he =>
      hv (uniqueOffset _ _ _ (he.trans (reverseSite j d).symm))
    simp [e]
  · simp

theorem endpointQuiet (t : Starting q j s u) (hb : Bath (Stage2.history s))
    {d : C19Neighbor} (hd : rise d = 1) :
    same (q 2) (Stage2.history s 2) (endSite j d) := by
  have hl : depth j < depth (endSite j d) := by rw [endDepth j hd]; omega
  rw [forced t.free 0,forced hb.free 0]
  apply locality _ (t.prev _ hl) (t.now _ hl)
  intro v
  apply t.now
  rw [stepDepth,endDepth j hd]
  have := (bounds v).1
  omega

end LightDeflection.Dynamic
