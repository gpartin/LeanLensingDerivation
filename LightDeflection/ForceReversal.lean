import LightDeflection.BeamImpulse
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (j : CubicSite)

/-- Late raw kicks exactly cancel the initial imbalance whenever
the two sides settle together. This uses a signed sum. -/
theorem impulseRemainder (s : ℝ) (i : CubicSite) (k : ℕ)
    (clear : Tendsto (fun n => gapField j s n i) atTop (𝓝 0)) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, gapForce j s (k+n) i) atTop
      (𝓝 (-(gapField j s (k+1) i - gapField j s k i))) := by
  let g := fun n => gapForce j s n i
  have h : Tendsto (fun n => Memory.impulse g (k+n)) atTop (𝓝 0) := by
    simpa only [Nat.add_comm k] using
      (tendsto_add_atTop_iff_nat k).mpr (clearedImpulse j s i clear)
  rw [(exactImpulse j s i k).1]
  have e := h.sub_const (Memory.impulse g k)
  rw [zero_sub] at e
  apply e.congr
  intro n
  simp only [Memory.impulse,Finset.sum_range_add,add_sub_cancel_left]
  rfl

theorem nonzeroKick (hj : 2 ≤ lateral j) (d : C19Neighbor) (hd : d ∈ outerThree) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, gapField j s 2 (endSite j d) = 0 ∧
      gapField j s 3 (endSite j d) ≠ 0 := by
  filter_upwards [Screen.chiSplit exampleLaunch (Real.pi/3) j d hj hd,
    environment.filter_mono nhdsWithin_le_nhds] with s split env
  have z := (Screen.atRest exampleLaunch (Real.pi/3) j d env.1 hd .chi).2
  simp only [gapField,oddPart,(Screen.mirroredSites exampleLaunch (Real.pi/3) j d).1]
  exact ⟨by rw [show launchField j s 2 (endSite j d) -
    launchField j s 2 (endSite j (flipDir d)) = 0 from z,zero_div],
    div_ne_zero (sub_ne_zero.mpr split) (by norm_num)⟩

set_option maxHeartbeats 600000 in
theorem forcedCancellation (hj : 2 ≤ lateral j) (d : C19Neighbor) (hd : d ∈ outerThree) :
    ∀ᶠ s : ℝ in 𝓝[>] 0,
      let i := endSite j d
      gapForce j s 1 i ≠ 0 ∧
      (Tendsto (fun n => gapField j s n i) atTop (𝓝 0) →
        Tendsto (fun N => ∑ n ∈ Finset.range N, gapForce j s (2+n) i) atTop
          (𝓝 (-gapForce j s 1 i))) := by
  filter_upwards [nonzeroKick j hj d hd] with s h
  let i := endSite j d
  have a : gapField j s 1 i = 0 := initialParity j s i 1 (Or.inr rfl)
  have b : gapField j s 2 i = 0 := h.1
  have eq : gapForce j s 1 i = gapField j s 3 i := by
    have r := gapLaw j s i 1
    simpa only [Memory.speed, Nat.reduceAdd,a,b,sub_zero] using r.symm
  dsimp only
  refine ⟨fun z => h.2 (eq.symm.trans z), ?_⟩
  intro clear
  have t := impulseRemainder j s i 2 clear
  rw [b,sub_zero,show (2:ℕ)+1=3 by rfl,← eq] at t
  exact t

end LightDeflection.Dynamic.Flyby.Modes
