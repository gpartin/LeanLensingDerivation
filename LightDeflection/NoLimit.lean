import LightDeflection.ReturnSum
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology


private theorem noCommonLimit {f : ℕ → ℝ} {a : ℝ} (ne : a ≠ 0)
    (h : ∀ n, f (3*n) = 0 ∧ f (3*n+2) = a) : ¬∃ x, Tendsto f atTop (𝓝 x) := by
  rintro ⟨x,hx⟩
  have u : Tendsto (fun n : ℕ => 3*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp only [id_eq]; omega) tendsto_id
  have v : Tendsto (fun n : ℕ => 3*n+2) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp only [id_eq]; omega) tendsto_id
  have l : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 x) :=
    (hx.comp u).congr fun n => (h n).1
  have r : Tendsto (fun _ : ℕ => a) atTop (𝓝 x) :=
    (hx.comp v).congr fun n => (h n).2
  exact ne ((tendsto_nhds_unique tendsto_const_nhds r).trans
    (tendsto_nhds_unique l tendsto_const_nhds))

/-- A bounded, spatially localized solution need not admit a limit for the
isolated change term. This control has no incident carrier or point source. -/
theorem noUniversalLimit (j : CubicSite) :
    ∃ q : History, Stage1.FreelyEvolves Wave.tick q ∧ (∀ n, q (n+3) = q n) ∧
      (∃ p : CubicSite, ∀ n i, (q n).chi i = 0 ∧ (i ≠ p → (q n).psi i = 0)) ∧
      (∀ n i d, current q n 0 i d = 0) ∧
      (∀ N, window q (screen j) N 0 sideways = 0) ∧
      ¬∃ z, Tendsto (changeSum q j) atTop (𝓝 z) := by
  obtain ⟨a,b,pos,neg,ab,ba,aa⟩ := amplitudes
  let p := endSite j 2
  have hp : p ∈ screen j := Finset.mem_image.mpr ⟨2,by decide,rfl⟩
  have armP : arm (lateral j) p = 1 := by
    rw [arm,show lateral p = lateral j + 1 by rw [show p = nb (lead j) 2 by rfl,
      lateralStep,leadSide,show skew 2 = 1 by decide]]
    push_cast
    ring
  have sq : 0 < b^2-a^2 := by nlinarith
  have nz : arm (lateral j) p * ((b^2-a^2)*(a*b)/2) ≠ 0 := by
    rw [armP,one_mul]
    have : b < 0 := by linarith
    exact div_ne_zero (mul_ne_zero sq.ne' (mul_ne_zero pos.ne' this.ne)) (by norm_num)
  refine ⟨triple p a b,tripleFree p ab ba aa,?_,?_,noCurrent _ _ _,?_,
    noCommonLimit nz (returnSum hp a b)⟩
  · intro n; simp [triple]
  · refine ⟨p,fun n i => ⟨rfl,?_⟩⟩
    intro h; simp [triple,oscillator,h]
  · intro N; simp [window,reading,noCurrent]

end LightDeflection.Dynamic
