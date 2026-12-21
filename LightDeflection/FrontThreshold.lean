import LightDeflection.EntranceRead
noncomputable section
namespace LightDeflection.EntranceTiming
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic hiding ratio
open LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes hiding A B
open LightDeflection.PulseSpeed
open LightDeflection.MaxwellReuse
open LightDeflection.PulseComparison
set_option maxHeartbeats 700000


/-- Uniform after normalization by launch amplitude. Allows all the
physical preparations, patches and receiver positions to vary. -/
theorem thresholdLoss (a : ℕ → Launch) (e s : ℕ → ℝ) (F : ℕ → Patch) (c : ℕ → ℤ)
    (i : ℕ → CubicSite) (m : ℕ → ℕ) (far : Tendsto m atTop atTop)
    (trials : ∀ᶠ n in atTop, Bath (Stage2.history (s n)) ∧
      depth (i n) = c n + 2*(m n:ℤ) ∧ (back^[m n]) (i n) ∈ F n) :
    Tendsto (fun n => size (packet (a n) (e n) (F n) (c n) (s n) (m n+1)) (i n) /
      |(a n).amp|) atTop (𝓝 0) := by
  have u := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/20) (by norm_num : (1:ℝ)/20 < 1)).comp far
  apply squeeze_zero' _ _ u
  · filter_upwards with n
    unfold size
    positivity
  · filter_upwards [trials] with n h
    exact (div_le_iff₀ (abs_pos.mpr (a n).lit)).mpr
      (spot (a n) (e n) (F n) (c n) h.1 (m n) (i n) h.2.1 h.2.2).2

/-- A fixed positive fractional threshold requires an arrival strictly
behind the causal front, even if the selected receiver changes. -/
theorem lateDetection (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ (a : Launch) (e : ℝ) (F : Patch) (c : ℤ) (s : ℝ),
    Bath (Stage2.history s) → ∀ i, depth i = c + 2*(m:ℤ) → (back^[m]) i ∈ F →
    ∀ k : ℕ, δ*|a.amp| ≤ size (packet a e F c s (k+1)) i → m < k := by
  have u := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/20) (by norm_num : (1:ℝ)/20 < 1)
  filter_upwards [u.eventually (gt_mem_nhds hd)] with m h
  intro a e F c s hb i pos hit k seen
  have p := abs_pos.mpr a.lit
  rcases lt_trichotomy k m with lt|eq|gt
  · have z := packetCone a e F c hb k i (by omega)
    rw [size,z.1,z.2.2.1,norm_zero,zero_add] at seen
    exact False.elim ((mul_pos hd p).not_ge seen)
  · subst k
    exact False.elim ((mul_lt_mul_of_pos_right h p).not_ge
      (seen.trans (spot a e F c hb m i pos hit).2))
  · exact gt

end LightDeflection.EntranceTiming
