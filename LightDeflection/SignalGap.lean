import LightDeflection.ModalFlux

noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- All four roots, including backwards modes. The lab time multiplier
is alpha*z. No regular choice of a phase branch is required. -/
theorem labGap {L : ℝ} {z : ℂ} (lo : 0 < L) (hi : L ≤ 96)
    (hz : z ∈ (characteristic L).roots.toFinset) :
    Complex.normSq (alpha*z) = 1 ∧ (alpha*z).re < alpha.re := by
  have aux (x : ℝ) (h : seen L x) :
      Complex.normSq (alpha*circle x) = 1 ∧ (alpha*circle x).re < alpha.re := by
    constructor
    · rw [map_mul,norm_unit reference_rotors.1,norm_unit (unit_circle x),mul_one]
    · have t := shiftPositive h
      simp only [Complex.mul_re,circle]
      unfold LeanMetric.shift at t
      linarith
  obtain ⟨a,b,c,d,_,_,_,_,_,_,ha,hb,hc,hd,eq⟩ := complete lo hi
  rw [eq] at hz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact aux a ha
  · exact aux b hb
  · exact aux c hc
  · exact aux d hd

theorem labStep {L : ℝ} {z : ℂ} (lo : 0 < L) (hi : L ≤ 96)
    (hz : z ∈ (characteristic L).roots.toFinset) :
    55/361 < Complex.normSq (alpha*z-1) := by
  obtain ⟨u,h⟩ := labGap lo hi hz
  have m : alpha.re < 1 - 55/722 := by
    have k := reference_data.2.2.2.2.1
    unfold alpha rotor dt
    simp only
    linarith
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,
    Complex.one_im] at u ⊢
  linarith only [u,h,m]

theorem noSlowLabPhase {L : ℕ → ℝ} {z : ℕ → ℂ}
    (h : ∀ᶠ n in atTop, 0 < L n ∧ L n ≤ 96 ∧ z n ∈ (characteristic (L n)).roots.toFinset) :
    ¬ Tendsto (fun n => alpha*z n) atTop (𝓝 1) := by
  intro e
  have a := (e.sub_const 1).norm
  simp only [sub_self,norm_zero] at a
  obtain ⟨n,⟨l,b,r⟩,q⟩ := (h.and (a.eventually (gt_mem_nhds
    (show (0:ℝ) < 1/4 by norm_num)))).exists
  have t := labStep l b r
  rw [Complex.normSq_eq_norm_sq] at t
  nlinarith [norm_nonneg (alpha*z n-1)]

end LightDeflection.Dynamic.Flyby.Modes
