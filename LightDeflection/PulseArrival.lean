import LightDeflection.PulseFar
import LightDeflection.PulsePeak
import LightDeflection.Entire
noncomputable section
namespace LightDeflection.PulseSpeed
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes

open LeanEinstein.Stage2

/-- Finite receiver schedule. The patch covers its backward cones.
The same launch is used at all readings. -/
def reading (σ y : ℝ) (ε : ℕ → ℝ) (F : ℕ → Patch)
    (m j : ℕ) (s : ℝ) (b : CubicSite) (n : ℕ) (i : CubicSite) :=
  ‖(runIn (bathAt σ b) (mask (F j) (train y (ε j) m)) s n).chi i 0‖ / |s|

theorem detector {y : ℝ} (h : High y) (σ : ℝ)
    (ε : ℕ → ℝ) (F : ℕ → Patch) (n : ℕ → ℕ) (i : ℕ → CubicSite) {z t : ℝ}
    (small : Tendsto ε atTop (𝓝[≠] 0))
    (space : Tendsto (fun j => ε j * (depth (i j):ℝ)) atTop (𝓝 z))
    (time : Tendsto (fun j => ε j * (n j:ℝ)) atTop (𝓝 t))
    (cover : ∀ j, reach {i j} (n j) ⊆ F j)
    (V : Set ℝ) (o : IsOpen V) (v : signal y z t ∈ V) :
    ∀ᶠ m in atTop, ∀ᶠ j in atTop, ∀ᶠ s : ℝ in 𝓝[≠] 0, ∀ᶠ b in cofinite,
      reading σ y ε F m j s b (n j) (i j) ∈ V := by
  filter_upwards [(localized (deriv pitch y*z-t)).eventually (o.mem_nhds v)] with m hm
  have k := (translation h m ε n i small space time).norm
  filter_upwards [k.eventually (o.mem_nhds hm),
    (small.mono_right nhdsWithin_le_nhds).eventually (trainLaws h m)] with j hj e
  change ‖read y _ _ _‖ ∈ V at hj
  rw [read,norm_div,carrierNorm,div_one] at hj
  have r := finiteRead e.1 _ _ _ (cover j) (i j) (by simp)
  filter_upwards [r.eventually (o.mem_nhds hj)] with s hs
  exact (farRead σ _ s (n j) (i j)).eventually (o.mem_nhds hs)

def mesh (j : ℕ) : ℝ := (j:ℝ)⁻¹
def sample (t : ℝ) (j : ℕ) := ⌊t*j⌋₊

theorem meshSmall : Tendsto mesh atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with j hj
  show (j:ℝ)⁻¹ ≠ 0
  positivity

theorem sampleLimit {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun j => mesh j * (sample t j:ℝ)) atTop (𝓝 t) := by
  have a : Tendsto (fun j => t-mesh j) atTop (𝓝 t) := by
    simpa using (meshSmall.mono_right nhdsWithin_le_nhds).const_sub t
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' a tendsto_const_nhds
  all_goals
    filter_upwards [eventually_gt_atTop (0:ℕ)] with j hj
    have p : 0 < (j:ℝ) := by positivity
    simp only [mesh,sample]
    field_simp
    linarith [Nat.floor_le (show 0 ≤ t*j by positivity),Nat.lt_floor_add_one (t*j),Nat.floor_le (show 0 ≤ (j:ℝ)*t by positivity),Nat.lt_floor_add_one ((j:ℝ)*t)]

def siteAt (z : ℝ) (j : ℕ) : CubicSite := ![0,sample (z/2) j,sample (z/2) j]

theorem siteLimit {z : ℝ} (hz : 0 ≤ z) :
    Tendsto (fun j => mesh j * (depth (siteAt z j):ℝ)) atTop (𝓝 z) := by
  have a := sampleLimit (show 0 ≤ z/2 by positivity)
  simpa [depth,siteAt,mul_add] using a.add a

def aperture (z : ℝ) (T : Finset ℝ) (j : ℕ) :=
  T.biUnion (fun t => reach {siteAt z j} (sample t j))

theorem arrived {y : ℝ} (h : High y) (σ : ℝ) {z : ℝ} (hz : 0 ≤ z)
    (T : Finset ℝ) (pos : ∀ t ∈ T, 0 ≤ t) (hit : deriv pitch y*z ∈ T) :
    ∀ F : ℕ → Patch, (∀ j, aperture z T j ⊆ F j) →
    ∀ᶠ m in atTop, ∀ᶠ j in atTop, ∀ᶠ s : ℝ in 𝓝[≠] 0, ∀ᶠ b in cofinite,
    ∀ t ∈ T, t ≠ deriv pitch y*z →
      reading σ y mesh F m j s b (sample t j) (siteAt z j) <
      reading σ y mesh F m j s b (sample (deriv pitch y*z) j) (siteAt z j) := by
  intro F cover
  have meas (t : ℝ) (ht : t ∈ T) := detector h σ mesh F (sample t) (siteAt z)
      meshSmall (siteLimit hz) (sampleLimit (pos t ht))
      (fun j _ hi => cover j (Finset.mem_biUnion.mpr ⟨t,ht,hi⟩))
  have each (t : ℝ) (ht : t ∈ T) :
      ∀ᶠ m in atTop, ∀ᶠ j in atTop, ∀ᶠ s : ℝ in 𝓝[≠] 0, ∀ᶠ b in cofinite,
      t ≠ deriv pitch y*z →
      reading σ y mesh F m j s b (sample t j) (siteAt z j) <
      reading σ y mesh F m j s b (sample (deriv pitch y*z) j) (siteAt z j) := by
    by_cases a : t = deriv pitch y*z
    · simp [a]
    have b : z ≠ (deriv pitch y)⁻¹*t := by
      intro e
      apply a
      rw [e,mul_inv_cancel_left₀ (positiveDelay h).ne']
    obtain ⟨r,p,q⟩ := exists_between ((peak h t).2.2 z b).1
    have hi := meas _ hit (Set.Ioi r) isOpen_Ioi (by simpa [signal] using q)
    have lo := meas t ht (Set.Iio r) isOpen_Iio p
    filter_upwards [hi,lo] with m u v
    filter_upwards [u,v] with j e f
    filter_upwards [e,f] with s g k
    filter_upwards [g,k] with i x l
    exact fun _ => lt_trans l x
  filter_upwards [(eventually_all_finset T).mpr each] with m u
  filter_upwards [(eventually_all_finset T).mpr u] with j e
  filter_upwards [(eventually_all_finset T).mpr e] with s g
  exact (eventually_all_finset T).mpr g

theorem uniqueCarrier {x y : ℝ} (hx : High x) (hy : High y) : x = y := by
  have strict {u v : ℝ} (hu : High u) (hv : High v) (uv : u < v) : False := by
    have grow (z : ℂ) (r : 1/2 < z.re) (i : 0 < z.im) :
        LeanMetric.shift z (-u) < LeanMetric.shift z (-v) := by
      have j := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos,hu.1]) hv.2.1.le uv
      have k := Real.sin_lt_sin_of_lt_of_le_pi_div_two
        (by linarith [Real.pi_pos,hv.2.1] : -(Real.pi/2) ≤ Real.pi-v)
        (by linarith [hu.1] : Real.pi-u ≤ Real.pi/2) (by linarith)
      rw [Real.sin_pi_sub,Real.sin_pi_sub] at k
      simp only [LeanMetric.shift,Real.cos_neg,Real.sin_neg]
      linarith only [mul_lt_mul_of_pos_left j (show 0 < z.re by linarith),
        mul_lt_mul_of_pos_left k i]
    obtain ⟨_,_,ar,ai,br,bi,_⟩ := reference_rotors
    have l : D t₀ u < D t₀ v := by
      have d := mul_lt_mul (sub_lt_sub_right (grow _ ar ai) (t₀*A))
        (sub_lt_sub_right (grow _ br bi) (t₀*B)).le
        (sub_pos.mpr hu.2.2.2.1) (sub_pos.mpr hv.2.2.1).le
      exact sub_lt_sub_right d _
    rw [hu.2.2.2.2,hv.2.2.2.2] at l
    exact lt_irrefl _ l
  exact le_antisymm (le_of_not_gt (strict hy hx)) (le_of_not_gt (strict hx hy))

theorem transit {y x z : ℝ} (h : High y) (hx : 0 ≤ x) (xz : x < z) :
    Tendsto (fun j => ((depth (siteAt z j):ℝ) - depth (siteAt x j)) /
      ((sample (deriv pitch y*z) j:ℝ) - sample (deriv pitch y*x) j))
      atTop (𝓝 (deriv pitch y)⁻¹) := by
  have hz := hx.trans xz.le
  have p := positiveDelay h
  have t := (sampleLimit (mul_nonneg p.le hz)).sub (sampleLimit (mul_nonneg p.le hx))
  have d := (siteLimit hz).sub (siteLimit hx)
  have r := d.div t (sub_ne_zero.mpr (mul_lt_mul_of_pos_left xz p).ne')
  rw [← mul_sub,show (z-x)/(deriv pitch y*(z-x)) = (deriv pitch y)⁻¹ by
    have := sub_pos.mpr xz
    field_simp] at r
  apply r.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with j hj
  simp only [← mul_sub]
  exact mul_div_mul_left _ _ (show mesh j ≠ 0 by unfold mesh; positivity)

end LightDeflection.PulseSpeed
