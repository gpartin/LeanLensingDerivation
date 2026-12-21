import LightDeflection.FloorMean
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

/-- Retain the endpoint and bypass debits, without credit for a favorable endpoint. -/
def protectedPush (n z N : ℕ) :=
  max 0 (pushTotal n z N - max 0 (edgeDebit n N z + max 0 (-other n N z)))

def directedShare (n m : ℕ) :=
  pitchStep n * ((protectedPush n (2*m) (76*n))^2 / loadTotal n (2*m) (76*n))

theorem shareLimit (n z N : ℕ) :
    (protectedPush n z N)^2 / loadTotal n z N ≤ 8/361 * sumMotion n z N := by
  have p : 0 ≤ sumMotion n z N := Finset.sum_nonneg fun k _ => motionPos ..
  have a : 0 ≤ loadTotal n z N := Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
  rcases a.eq_or_lt with h|h
  · rw [← h,div_zero]
    positivity
  apply (div_le_iff₀ h).mpr
  rw [mul_comm]
  apply le_trans _ (pushBound n z N)
  by_cases t : pushTotal n z N ≤ 0
  · rw [protectedPush,max_eq_left (sub_nonpos.mpr (t.trans (le_max_left ..))),zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  have v := lt_of_not_ge t
  exact pow_le_pow_left₀ (le_max_left ..) (max_le v.le
    (sub_le_self _ (le_max_left ..))) 2

theorem sharePass (n m : ℕ) (a : 0 < directedShare n m) : passes 76 n (2*m) := by
  apply (passesIff ..).mpr
  by_contra! h
  have e : protectedPush n (2*m) (76*n) = 0 :=
    max_eq_left (sub_nonpos.mpr (h.trans (le_max_right ..)))
  simp [directedShare,e] at a

theorem shareBound (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    361/8 * directedShare n m ≤ workMean n m := by
  have a := mul_le_mul_of_nonneg_left (shareLimit n (2*m) (76*n))
    (by unfold pitchStep PulseSpeed.mesh; positivity : 0 ≤ pitchStep n)
  rw [meanExact _ _ hn hm,directedShare]
  linarith only [a]

theorem shareSurvival (m : ℕ → ℕ) (r : ∀ n, n ≤ m n ∧ m n ≤ 2*n)
    {b η : ℝ} (hb : 0 < b) (h : ∀ᶠ n in atTop, b ≤ directedShare n (m n))
    (u : η < b/16) :
    ∀ᶠ n in atTop, passes 76 n (2*(m n)) ∧
      361/8*b ≤ workMean n (m n) ∧ η ≤ afterAt 76 n (m n) := by
  have a := prefixGone 76 (by decide) m r
  filter_upwards [eventually_gt_atTop (0:ℕ),h,
    a.eventually (gt_mem_nhds (sub_pos.mpr u))] with n hn v e
  change collectedAt 76 n (m n) - afterAt 76 n (m n) < b/16-η at e
  have hm := hn.trans_le (r n).1
  have p := shareBound n _ hn hm
  refine ⟨sharePass n _ (hb.trans_le v),by linarith only [p,v],?_⟩
  linarith only [e,v,p,(meanBounds n _ hn hm (r n).2).2]

end LightDeflection.Receiver
