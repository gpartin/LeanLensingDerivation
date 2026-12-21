import LightDeflection.ChargeTurn
import Companion.Motion

noncomputable section
namespace MixedClock
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection LightDeflection.Dynamic LightDeflection.Dynamic.Flyby
open LightDeflection.Matter LightDeflection.MetricTransfer LightDeflection.MixedOnset
open LightDeflection.ChargeTurn
open scoped LeanEinstein.Stage2

variable {A : Patch} {w : History}

def tick (A : Patch) (w : History) (j : CubicSite) (s : ℝ) (n : ℕ) :=
  (1/19)*(V37CycleClockLoad.clock (MixedOnset.packet A w s n) j / (χref/19))

/-- Use Newton's clock on the actual mixed history. Its original
detector can be inside the packet, so require a site outside the cone. -/
theorem exterior (A : Patch) (w : History) (j : CubicSite) (N : ℕ)
    (off : j ∉ reach A N) :
    ∀ᶠ s : ℝ in 𝓝 0, ∃ h : ℝ, 0 < h ∧ ∀ n ≤ N, tick A w j s (n+1) = h := by
  have p : ∀ᶠ s : ℝ in 𝓝 0, 0 < radius s (c19SliceKernel j) / χref := by
    have a : ContinuousAt (fun s => radius s (c19SliceKernel j) / χref) 0 := by
      unfold radius
      fun_prop
    exact a.eventually (lt_mem_nhds (by norm_num [radius] :
      0 < radius 0 (c19SliceKernel j) / χref))
  filter_upwards [environment,LeanNewton.readout,p] with s hs hn hp
  refine ⟨(1/19)*(radius s (c19SliceKernel j)/χref), by positivity, ?_⟩
  intro n h
  have b := valid A w hs.1
  have miss : j ∉ reach A n := fun x => off (reachMono A h x)
  have e := (footprint b.body b.background b.support n j miss).2.2
  have eq : V37CycleClockLoad.clock (MixedOnset.packet A w s (n+1)) j =
      V37CycleClockLoad.clock (history s (n+1)) j := by
    unfold V37CycleClockLoad.clock V37CycleClockLoad.y
    rw [e]
  rw [tick,eq,(hn.2 (n+1) j).2.2]
  ring

/-- The two-site release has an inward first acceleration under the
same source strengths for which the packet first moves outward. -/
theorem different (n : ℕ) (hn : 0 < n) {a : ℝ} (ha : a ≠ 0)
    (p : polar (w 0)) (q : polar (w 1)) (pos : 0 < MixedOnset.initial A w)
    (out : MixedOnset.coefficient A w < 0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < LeanNewton.Motion.timed n a s ∧ shift A w s 2 < 0 := by
  filter_upwards [(LeanNewton.Motion.release n hn ha).2,positionTwo p q pos out] with s h e
  exact ⟨h.2.2.2,sub_neg.mpr e⟩

def speed (A : Patch) (w : History) (j : CubicSite) (s : ℝ) (n : ℕ) :=
  (shift A w s (n+1) - shift A w s n) / tick A w j s (n+1)

/-- Same-history clock comparison of consecutive control-subtracted
increments. No cut on either peak and no velocity imposed. -/
theorem turn (j : CubicSite) (off : j ∉ reach A 2)
    (p : polar (w 0)) (q : polar (w 1)) (pos : 0 < MixedOnset.initial A w)
    (out : MixedOnset.coefficient A w < 0)
    (lo : -(200 * ChargeTurn.slope A w 3 + MixedOnset.coefficient A w) < 0)
    (hi : 16 * ChargeTurn.slope A w 3 + MixedOnset.coefficient A w < 0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, speed A w j s 1 < 0 ∧ 0 < speed A w j s 2 ∧
      speed A w j s 1 + speed A w j s 2 < 0 := by
  filter_upwards [partialReturn p q pos out lo hi,
    (exterior A w j 2 off).filter_mono nhdsWithin_le_nhds,
    environment.filter_mono nhdsWithin_le_nhds] with s r cl h
  obtain ⟨t,pt,eq⟩ := cl
  have e : shift A w s 1 = 0 := sub_eq_zero.mpr (positionOne p q A h.1)
  unfold speed
  have sum : shift A w s 2 + (shift A w s 3 - shift A w s 2) = shift A w s 3 := by abel
  rw [eq 1 (by decide),eq 2 (by decide),e,sub_zero,← add_div,sum]
  exact ⟨div_neg_of_neg_of_pos (r.1.trans r.2.1) pt,div_pos (sub_pos.mpr r.1) pt,
    div_neg_of_neg_of_pos r.2.1 pt⟩

#print axioms exterior
#print axioms different
#print axioms turn
end MixedClock
