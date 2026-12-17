import LightDeflection.PairedChanges
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology


theorem oddTimes : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
  tendsto_atTop_mono (fun n => by simp only [id_eq]; omega) tendsto_id

/-- Passing from paired to all observation lengths needs control of
the intermediate sample. This cannot be dropped for an oscillatory history. -/
theorem pairedLimit {U : ℕ → ℝ} {x : ℝ}
    (small : Tendsto (fun n => U (n+1) - U n) atTop (𝓝 0)) :
    Tendsto U atTop (𝓝 x) ↔ Tendsto (fun k => U (2*k+1)) atTop (𝓝 x) := by
  refine ⟨fun h => h.comp oddTimes,fun h => ?_⟩
  have even : Tendsto (fun k => U (2*k+2)) atTop (𝓝 x) := by
    have r := (small.comp oddTimes).add h
    simpa only [Function.comp_def,sub_add_cancel,zero_add] using r
  apply tendsto_def.mpr
  intro s hs
  obtain ⟨N,a⟩ := eventually_atTop.1 (h.eventually hs)
  obtain ⟨M,b⟩ := eventually_atTop.1 (even.eventually hs)
  apply eventually_atTop.2
  refine ⟨2*(N+M)+2,fun k hk => ?_⟩
  by_cases r : k % 2 = 1
  · have eq : k = 2*(k/2)+1 := by omega
    rw [eq]; exact a _ (by omega)
  · have eq : k = 2*((k-2)/2)+2 := by omega
    rw [eq]; exact b _ (by omega)

theorem grouped (q : History) (j : CubicSite) {x : ℝ}
    (small : Tendsto (fun n => changeSum q j (n+1) - changeSum q j n) atTop (𝓝 0)) :
    Tendsto (changeSum q j) atTop (𝓝 x) ↔
      Tendsto (fun N => ∑ k ∈ Finset.range N, residual q j k) atTop (𝓝 (x - changeSum q j 1)) := by
  rw [pairedLimit small]
  constructor
  · intro h
    apply (h.sub_const (changeSum q j 1)).congr
    intro n
    rw [accumulated,add_sub_cancel_left]
  · intro h
    have p := h.const_add (changeSum q j 1)
    rw [add_sub_cancel] at p
    exact p.congr fun n => (accumulated _ _ _).symm

end LightDeflection.Dynamic
