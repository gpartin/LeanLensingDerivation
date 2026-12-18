import LightDeflection.TrailingMass
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

def keepsInward (f : ℕ → ℝ) := ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop, a ≤ f n

def admitsTail (j : CubicSite) (cut : ℕ → ℤ) :=
  ∀ᶠ n in atTop, depth j < cut n ∧ cut n + 2 ≤ tipCut j n

variable (j : CubicSite) (s : ℝ) (cut : ℕ → ℤ)
def ownHeading (n : ℕ) := trailMoment j s n (cut n) (inwardAxis j) /
    trailMoment j s n (cut n) (ahead j)

theorem tailQuotient {n : ℕ} (lag : cut n ≤ tipCut j n) :
    trailingShare j s cut (tipCut j) n =
    trailMoment j s n (cut n) (inwardAxis j) / frontMoment j s (cut n) (ahead j) n := by
  rw [trailingShare,exactExcess,exactExcess,zero_mul,zero_mul,sub_zero,sub_zero,
    beamMoment,beamMoment,momentSplit j s n lag,add_sub_cancel_right]
  rfl

theorem ownIff (bath : Bath (Stage2.history s)) (valid : admitsTail j cut) :
    keepsInward (heading j s cut) ↔ keepsInward (ownHeading j s cut) := by
  have small (a : ℝ) (ha : 0 < a) : ∀ᶠ n : ℕ in atTop, (n:ℝ)⁻¹ < a :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds ha)
  constructor
  · rintro ⟨a,ha,h⟩
    refine ⟨a/2,by positivity,?_⟩
    filter_upwards [valid,h,small (a/2) (by positivity),eventually_gt_atTop (0:ℕ)] with n g z e hn
    have u : cut n ≤ tipCut j n := by omega
    have b := omitTip j s cut bath hn g.1 u
    have p := (strictlyForward j bath hn g.1 u).2
    have q := (trailLive j s n bath g.1 g.2).1
    have T : a/2 ≤ trailingShare j s cut (tipCut j) n := by linarith only [z,e,(abs_le.mp b).2]
    rw [tailQuotient j s cut u,le_div_iff₀ p] at T
    rw [ownHeading,le_div_iff₀ q]
    apply le_trans _ T
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [momentSplit j s n u]
    exact le_add_of_nonneg_right (strictlyForward j bath hn (g.1.trans_le u) le_rfl).2.le
  · rintro ⟨a,ha,h⟩
    refine ⟨a/1064,by positivity,?_⟩
    filter_upwards [valid,h,small (a/1064) (by positivity),eventually_gt_atTop (0:ℕ)] with n g z e hn
    have u : cut n ≤ tipCut j n := by omega
    have p := (strictlyForward j bath hn g.1 u).2
    have q := (trailLive j s n bath g.1 g.2).1
    rw [ownHeading,le_div_iff₀ q] at z
    have T : a/532 ≤ trailingShare j s cut (tipCut j) n := by
      rw [tailQuotient j s cut u,le_div_iff₀ p]
      linarith only [z,mul_le_mul_of_nonneg_left (comparable j s n g.1 g.2) ha.le]
    have b := omitTip j s cut bath hn g.1 u
    linarith only [T,e,(abs_le.mp b).1]

theorem energyIff (valid : admitsTail j cut) :
    keepsInward (fun n => frontEnergy j s (cut n) n) ↔
    keepsInward (fun n => stripEnergy j s n (cut n) (tipCut j n)) := by
  constructor
  · rintro ⟨a,ha,h⟩
    refine ⟨a/178,by positivity,?_⟩
    filter_upwards [valid,h,eventually_gt_atTop (0:ℕ)] with n g z hn
    linarith only [z,trailShare j s n hn g.2]
  · rintro ⟨a,ha,h⟩
    refine ⟨a,ha,?_⟩
    filter_upwards [valid,h] with n g z
    rw [energySplit j s n (show cut n ≤ tipCut j n by omega)]
    exact le_add_of_le_of_nonneg z (Finset.sum_nonneg fun _ _ => Carrier.positive ..)

end LightDeflection.Dynamic.Flyby.Modes
