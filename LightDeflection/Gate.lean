import LightDeflection.TipMeter
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (a : Launch) (e : ℝ) (A : Patch) (c : ℤ) {s : ℝ}

theorem before (hb : Bath (Stage2.history s)) (i : CubicSite)
    (N : ℕ) (h : c+2*((N:ℤ)+1) ≤ depth i) (axis : C19Neighbor → ℝ) :
    contrast a e A c s {i} N 0 axis = 0 := by
  rw [transverseOnly,window]
  apply Finset.sum_eq_zero
  intro n hn
  rw [Finset.sum_singleton,reading]
  apply Finset.sum_eq_zero
  intro d _
  have hn' := Finset.mem_range.mp hn
  have u := packetCone a e A c hb n i (by omega)
  have v := packetCone a e A c hb n (nb i d) (by
    rw [stepDepth]
    have := (bounds d).1
    omega)
  rw [current,quiet (q:=packet a e A c s) (n:=n) v,quiet (q:=packet a e A c s) (n:=n) u]
  ring

theorem addTick (i : CubicSite) (N : ℕ) (axis : C19Neighbor → ℝ) :
    contrast a e A c s {i} (N+1) 0 axis =
    contrast a e A c s {i} N 0 axis + reading (packet a e A c s) N 0 i axis := by
  rw [transverseOnly,transverseOnly,window,window,Finset.sum_range_succ,Finset.sum_singleton]

private theorem liftReading (F G : (C19Neighbor → ℝ) → ℝ) (α : ℝ)
    (eq : ∀ d, F d = 0 + G d)
    (h : G sideways = 0 ∧ G forward = α ∧ 0 < G forward) :
    F sideways = 0 ∧ 0 < F forward := by
  rw [eq sideways,eq forward,zero_add,zero_add]
  exact ⟨h.1,h.2.2⟩

set_option maxHeartbeats 800000 in
/-- Include all samples up to and including first arrival. -/
theorem firstWindow :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ (n : ℕ) (i : CubicSite),
    depth i = c+2*((n:ℤ)+1) → (back^[n+1]) i ∈ A →
      contrast a e A c s {i} (n+1) 0 sideways = 0 ∧
      0 < contrast a e A c s {i} (n+1) 0 forward := by
  filter_upwards [environment,firstDirection a e A c] with s h t
  intro n i hi lit
  refine liftReading (contrast a e A c s {i} (n+1) 0) (reading (packet a e A c s) n 0 i)
    (motion (packet a e A c s) (n+1) 0 i) ?_ (t n i hi lit)
  intro d
  exact (addTick a e A c (s:=s) i n d).trans
    (congrArg (fun r => r + reading (packet a e A c s) n 0 i d) (before a e A c h.1 i n hi.ge d))

theorem nullEarlyRate (n : ℕ) (i : CubicSite)
    (hi : depth i = c+2*((n:ℤ)+1)) (lit : (back^[n+1]) i ∈ A) :
    HasDerivAt (fun s => contrast a e A c s {i} (n+1) 0 sideways /
      contrast a e A c s {i} (n+1) 0 forward) 0 0 ∧
    0 < contrast a e A c 0 {i} (n+1) 0 forward := by
  have h := firstWindow a e A c
  refine ⟨(hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq ?_,(h.self_of_nhds n i hi lit).2⟩
  filter_upwards [h] with s hs
  rw [(hs n i hi lit).1,zero_div]

/-- A fixed observation time gives no distant signal. -/
theorem fixedWindow (hb : Bath (Stage2.history s)) (N : ℕ) (axis : C19Neighbor → ℝ)
    (sites : ℕ → CubicSite) (far : Tendsto (fun n => depth (sites n)) atTop atTop) :
    ∀ᶠ n in atTop, contrast a e A c s {sites n} N 0 axis = 0 := by
  filter_upwards [far.eventually_ge_atTop (c+2*((N:ℤ)+1))] with n hn
  exact before a e A c hb _ N hn axis

end LightDeflection.Dynamic
