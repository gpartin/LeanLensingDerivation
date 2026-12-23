import LightDeflection.Front
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (a : Launch) (e : ℝ) (cut : ℤ) {b : ℕ → Q}

def run (b : ℕ → Q) := cross cut (beam a e) b

theorem first (hb : Bath b) (i : CubicSite) (hi : depth i = cut + 2) :
    let q := run a e cut b
    (q 2).chi i 0 = gain*(beam a e 1).chi (back i) 0 ∧
    (q 2).psi i 0 = 0 ∧ (q 2).chi i 0 ≠ 0 ∧
    W (q 2) i 1 = (q 2).chi i 0 * (b 2).psi i 2 := by
  intro q
  have t : Arrival q b 0 i :=
    incoming (Wave.native_wave (mode a) e) hb.free hb.axis 0 i (by omega)
  have orig : same (q 1) (beam a e 1) (back i) := by
    simp [same,q,run,cross,Stage1.InfiniteDynamics.evolve,join,retreat,hi]
  have hw : W (q 1) (back i) 1 = 0 :=
    (seed a e cut b (back i) (by rw [retreat]; omega)).2.2
  have v : (q 2).psi i 0 = 0 := by simpa [hw] using t.psi
  have h := (front a e cut hb 1 i (by omega)).1.signal
  refine ⟨?_,v,h.resolve_right (not_not.mpr v),?_⟩
  · simpa [hw,orig.2] using t.chi
  · simp [wedge,v,show (q 2).psi i 2 = _ from t.matter]

/-- The new matter component comes from the previous site's area and
the receiving regulator. Both phases are retained. -/
theorem second (hb : Bath b) (i : CubicSite) (hi : depth i = cut+4) :
    let q := run a e cut b
    let j := back i
    let A := gain*(q 2).chi j 0
    (q 3).chi i 0 = A*(1+star ((b 2).psi i 2)*(b 2).psi j 2/361) ∧
    (q 3).psi i 0 = A*(-star ((b 2).chi i 2)*(b 2).psi j 2/361) ∧
    A ≠ 0 ∧ (q 3).psi i 0 ≠ 0 := by
  intro q j A
  have t : Arrival q b 1 i :=
    incoming (Wave.native_wave (mode a) e) hb.free hb.axis 1 i (by omega)
  obtain ⟨_,_,u,w⟩ := first a e cut hb j (by rw [show j=back i from rfl,retreat]; omega)
  have r : (b 2).chi i 2 ≠ 0 := norm_pos_iff.mp (by linarith [(hb.radius 2 i).1])
  have w' : W (q 2) (back i) 1 = (q 2).chi j 0 * (b 2).psi j 2 := w
  have v : (q 3).psi i 0 = A*(-star ((b 2).chi i 2)*(b 2).psi j 2/361) := by
    rw [show (q 3).psi i 0 = _ from t.psi,w']
    unfold A
    ring
  have lit : A ≠ 0 := mul_ne_zero gainNe u
  refine ⟨?_,v,lit,?_⟩
  · rw [show (q 3).chi i 0 = _ from t.chi,w']
    unfold A j
    ring
  · rw [v]
    simp [lit,r,hb.present]

theorem transmission :
    ∀ᶠ s : ℝ in 𝓝 0, let q := run a e cut (Stage2.history s)
      Stage1.FreelyEvolves Wave.tick q ∧
      (∀ i, depth i = cut+2 → (q 2).chi i 0 ≠ 0 ∧ (q 2).psi i 0 = 0) ∧
      (∀ i, depth i = cut+4 → (q 3).psi i 0 ≠ 0) ∧
      ∀ (n : ℕ) i, depth i = cut+2*(n:ℤ) →
        0 < size (q (n+1)) i ∧ size (q (n+1)) i ≤ (1/20:ℝ)^n*|a.amp| := by
  filter_upwards [environment] with s hs
  have hb := hs.1
  refine ⟨free _ _ _,fun i hi => ?_,fun i hi => (second a e cut hb i hi).2.2.2,?_⟩
  · have h := first a e cut hb i hi
    exact ⟨h.2.2.1,h.2.1⟩
  · intro n i hi
    obtain ⟨h,bd⟩ := front a e cut hb n i hi
    refine ⟨?_,bd⟩
    unfold size
    rcases h.signal with u | v
    · exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr u) (norm_nonneg _)
    · exact add_pos_of_nonneg_of_pos (norm_nonneg _) (norm_pos_iff.mpr v)

end LightDeflection.Dynamic
