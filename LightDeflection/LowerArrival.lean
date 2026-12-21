import LightDeflection.LowTrain
noncomputable section
namespace LightDeflection.PulseComparison
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic hiding ratio
open LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes hiding A B
open LightDeflection.PulseSpeed
open LightDeflection.MaxwellReuse

open LeanEinstein.Stage2
def lowSignal (y z t : ℝ) := |Real.sinc ((deriv lowPitch y*z-t)/2)|

theorem lowPeak {y : ℝ} (h : Low y) (t : ℝ) :
    0 < (deriv lowPitch y)⁻¹ ∧ lowSignal y ((deriv lowPitch y)⁻¹*t) t = 1 ∧
    ∀ z, z ≠ (deriv lowPitch y)⁻¹*t → lowSignal y z t < 1 ∧
      lowSignal y z t ≤ 2 / |deriv lowPitch y*z-t| := by
  have p := (lowSpeed h).1
  refine ⟨inv_pos.mpr p,by simp [lowSignal,p.ne'],?_⟩
  intro z hz
  have a : deriv lowPitch y*z-t ≠ 0 := sub_ne_zero.mpr (fun e =>
    hz (by rw [← e,inv_mul_cancel_left₀ p.ne']))
  have b : (deriv lowPitch y*z-t)/2 ≠ 0 := by positivity
  unfold lowSignal
  rw [Real.sinc_of_ne_zero b,abs_div]
  constructor
  · exact (div_lt_one (abs_pos.mpr b)).mpr (Real.abs_sin_lt_abs b)
  · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [show (2:ℝ) / |deriv lowPitch y*z-t| * (|deriv lowPitch y*z-t|/2) = 1 by field_simp]
    exact Real.abs_sin_le_one _

def lowReading (σ y : ℝ) (ε : ℕ → ℝ) (F : ℕ → Patch)
    (m j : ℕ) (s : ℝ) (b : CubicSite) (n : ℕ) (i : CubicSite) :=
  ‖(runIn (bathAt σ b) (mask (F j) (lowTrain y (ε j) m)) s n).chi i 0‖ / |s|

theorem lowDetector {y : ℝ} (h : Low y) (σ : ℝ)
    (ε : ℕ → ℝ) (F : ℕ → Patch) (n : ℕ → ℕ) (i : ℕ → CubicSite) {z t : ℝ}
    (small : Tendsto ε atTop (𝓝[≠] 0))
    (space : Tendsto (fun j => ε j * (depth (i j):ℝ)) atTop (𝓝 z))
    (time : Tendsto (fun j => ε j * (n j:ℝ)) atTop (𝓝 t))
    (cover : ∀ j, reach {i j} (n j) ⊆ F j)
    (V : Set ℝ) (o : IsOpen V) (v : lowSignal y z t ∈ V) :
    ∀ᶠ m in atTop, ∀ᶠ j in atTop, ∀ᶠ s : ℝ in 𝓝[≠] 0, ∀ᶠ b in cofinite,
      lowReading σ y ε F m j s b (n j) (i j) ∈ V := by
  filter_upwards [(localized (deriv lowPitch y*z-t)).eventually (o.mem_nhds v)] with m hm
  have k := (lowTranslation h m ε n i small space time).norm
  filter_upwards [k.eventually (o.mem_nhds hm),
    (small.mono_right nhdsWithin_le_nhds).eventually (lowTrainLaws h m)] with j hj e
  change ‖lowRead y _ _ _‖ ∈ V at hj
  rw [lowRead,norm_div,lowCarrierNorm,div_one] at hj
  have r := finiteRead e.1 _ _ _ (cover j) (i j) (by simp)
  filter_upwards [r.eventually (o.mem_nhds hj)] with s hs
  exact (farRead σ _ s (n j) (i j)).eventually (o.mem_nhds hs)

theorem lowArrived {y : ℝ} (h : Low y) (σ : ℝ) {z : ℝ} (hz : 0 ≤ z)
    (T : Finset ℝ) (pos : ∀ t ∈ T, 0 ≤ t) (hit : deriv lowPitch y*z ∈ T) :
    ∀ F : ℕ → Patch, (∀ j, aperture z T j ⊆ F j) →
    ∀ᶠ m in atTop, ∀ᶠ j in atTop, ∀ᶠ s : ℝ in 𝓝[≠] 0, ∀ᶠ b in cofinite,
    ∀ t ∈ T, t ≠ deriv lowPitch y*z →
      lowReading σ y mesh F m j s b (sample t j) (siteAt z j) <
      lowReading σ y mesh F m j s b (sample (deriv lowPitch y*z) j) (siteAt z j) := by
  intro F cover
  have meas (t : ℝ) (ht : t ∈ T) := lowDetector h σ mesh F (sample t) (siteAt z)
      meshSmall (siteLimit hz) (sampleLimit (pos t ht))
      (fun j _ hi => cover j (Finset.mem_biUnion.mpr ⟨t,ht,hi⟩))
  have each (t : ℝ) (ht : t ∈ T) :
      ∀ᶠ m in atTop, ∀ᶠ j in atTop, ∀ᶠ s : ℝ in 𝓝[≠] 0, ∀ᶠ b in cofinite,
      t ≠ deriv lowPitch y*z →
      lowReading σ y mesh F m j s b (sample t j) (siteAt z j) <
      lowReading σ y mesh F m j s b (sample (deriv lowPitch y*z) j) (siteAt z j) := by
    by_cases a : t = deriv lowPitch y*z
    · simp [a]
    have b : z ≠ (deriv lowPitch y)⁻¹*t := by
      intro e
      apply a
      rw [e,mul_inv_cancel_left₀ ((lowSpeed h).1).ne']
    obtain ⟨r,p,q⟩ := exists_between ((lowPeak h t).2.2 z b).1
    have hi := meas _ hit (Set.Ioi r) isOpen_Ioi (by simpa [lowSignal] using q)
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

theorem lowTransit {y x z : ℝ} (h : Low y) (hx : 0 ≤ x) (xz : x < z) :
    Tendsto (fun j => ((depth (siteAt z j):ℝ) - depth (siteAt x j)) /
      ((sample (deriv lowPitch y*z) j:ℝ) - sample (deriv lowPitch y*x) j))
      atTop (𝓝 (deriv lowPitch y)⁻¹) := by
  have hz := hx.trans xz.le
  have p := (lowSpeed h).1
  have t := (sampleLimit (mul_nonneg p.le hz)).sub (sampleLimit (mul_nonneg p.le hx))
  have d := (siteLimit hz).sub (siteLimit hx)
  have r := d.div t (sub_ne_zero.mpr (mul_lt_mul_of_pos_left xz p).ne')
  rw [← mul_sub,show (z-x)/(deriv lowPitch y*(z-x)) = (deriv lowPitch y)⁻¹ by
    have := sub_pos.mpr xz
    field_simp] at r
  apply r.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with j hj
  simp only [← mul_sub]
  exact mul_div_mul_left _ _ (show mesh j ≠ 0 by unfold mesh; positivity)


end LightDeflection.PulseComparison
