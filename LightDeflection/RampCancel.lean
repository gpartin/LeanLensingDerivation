import LightDeflection.RampChannel
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

theorem trackSeed (p : Shot) {m : ℕ} (hm : 0 < m) :
    ‖track alpha (probeForce p m) m‖ ≤ (1/20:ℝ)^m*p.scale := by
  have z : probeChi p m m = 0 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    exact (packetCone p.a p.e p.F (depth p.j) environment.self_of_nhds.1 k
      (p.station (k+1)) (by rw [p.rangeLaw]; omega)).1
  rw [(channelNorm reference_rotors.1 (probeDriven p hm) m).1,z,mul_zero,sub_zero]
  exact (le_add_of_nonneg_right (norm_nonneg ((p.run (m+1)).psi (p.station m) 0))).trans
    (p.firstBand hm).2

theorem rampBound (p : Shot) {m N : ℕ} (hm : 0 < m) (h : m ≤ N) :
    |ramp p m N| ≤ variation 1 (channel p m) m N / 0.36 +
      ((N-m:ℕ):ℝ) * ((1/20:ℝ)^m*p.scale) := by
  rw [channelSum p hm h]
  apply (abs_sub _ _).trans
  apply add_le_add
  · refine (Complex.abs_re_le_norm _).trans ?_
    rw [← interval alpha (channel p m) h,le_div_iff₀ (by norm_num : (0:ℝ)<0.36),mul_comm]
    have a : 0.36 ≤ ‖alpha-1‖ := by
      have w := Complex.im_le_norm (alpha-1)
      simp only [Complex.sub_im,Complex.one_im,sub_zero] at w
      exact LightDeflection.MaxwellReuse.alphaBounds.2.2.1.le.trans w
    exact (mul_le_mul_of_nonneg_right a (show 0 ≤ remainder alpha (channel p m) m N from
      norm_nonneg _)).trans (gapBound reference_rotors.1 _ _ h)
  · rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (trackSeed p hm))
      (Nat.cast_nonneg _)

end LightDeflection.Receiver
