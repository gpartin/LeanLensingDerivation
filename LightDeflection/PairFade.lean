import LightDeflection.PairStep
noncomputable section
namespace LightDeflection.Marker
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000
open LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LightDeflection.EntranceTiming
open LightDeflection.PulseSpeed LightDeflection.Receiver

set_option maxHeartbeats 300000

theorem clamp (x e : ℝ) (t : x^2 = (2/361:ℝ)^2 * (4*Real.sin e^2)) :
    x ≤ 4/361 * |Real.sin e| := by
  nlinarith only [t,sq_abs (Real.sin e),abs_nonneg (Real.sin e)]

theorem seedValue (z : ℂ) (e : ℝ) (h : Complex.normSq z = (2/361:ℝ)^2 * (4*Real.sin e^2))
    (u : 0 < e) (v : e < Real.pi) : 0 < ‖z‖ ∧ ‖z‖ ≤ 4/361 * |Real.sin e| := by
  have sinPos := Real.sin_pos_of_pos_of_lt_pi u v
  have p : 0 < Complex.normSq z := h.symm ▸ (by positivity : 0 < (2/361:ℝ)^2 * (4*Real.sin e^2))
  rw [Complex.normSq_eq_norm_sq] at h
  exact ⟨norm_pos_iff.mpr (Complex.normSq_pos.mp p),clamp _ _ h⟩

theorem scaledSeed (n : ℕ) (s : ℝ) (hn : 0 < n) :
    0 < leadingGap n s 0 ∧ (n:ℝ) * leadingGap n s 0 ≤ 4/361 := by
  have e := (firstTransfer n s (axisCell 1) (axisDepth 1)).2
  have a : 0 < pitchStep n := by unfold pitchStep mesh; positivity
  have b : pitchStep n ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn : (1:ℝ) ≤ n)
  obtain ⟨p,l⟩ := seedValue (contrast n s 2 (axisCell 1)) (pitchStep n)
    (firstPower n s hn) a (by linarith [Real.pi_gt_three])
  simp only [leadingGap,distanceAt,Nat.mul_zero,Nat.zero_add,matterDiff,e,sub_self,norm_zero,add_zero]
  have u : |Real.sin (pitchStep n)| ≤ pitchStep n :=
    Real.abs_sin_le_abs.trans_eq (abs_of_pos a)
  refine ⟨p,?_⟩
  calc
    _ ≤ (n:ℝ) * (4/361 * pitchStep n) := mul_le_mul_of_nonneg_left
      (l.trans (mul_le_mul_of_nonneg_left u (by norm_num))) (by positivity)
    _ = _ := by unfold pitchStep mesh; field_simp

theorem atCut (n m : ℕ) {s : ℝ} (hb : Bath (Stage2.history s)) (hn : 0 < n) :
    0 < leadingGap n s m ∧
    (n:ℝ) * leadingGap n s m ≤ (1/26:ℝ)^m * (4/361) := by
  obtain ⟨a,b⟩ := gapBounds n m hb
  obtain ⟨c,d⟩ := scaledSeed n s hn
  refine ⟨lt_of_lt_of_le (by positivity) a,?_⟩
  apply (mul_le_mul_of_nonneg_left b (by positivity : (0:ℝ) ≤ n)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left d (by positivity)

theorem fading (m : ℕ → ℕ) (r : ∀ n, n ≤ m n) {s : ℝ} (hb : Bath (Stage2.history s)) :
    Tendsto (fun n : ℕ => (n:ℝ) * leadingGap n s (m n)) atTop (𝓝 0) := by
  have p := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/26)
    (by norm_num)).mul_const (4/361)
  rw [zero_mul] at p
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds p
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact mul_nonneg (by positivity) (atCut n (m n) hb hn).1.le
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (atCut n (m n) hb hn).2.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (r n)) (by norm_num))

open LeanMetric
def firstChi (n k : ℕ) := contrast n 0 (k+2) (axisCell (2*k+1))
def firstPsi (n k : ℕ) := matterDiff n 0 (k+2) (axisCell (2*k+1))

theorem nextTurn (n k : ℕ) (h : ‖firstPsi n k‖ ≤ ‖firstChi n k‖) :
    ‖firstPsi n (k+1)‖ ≤ ‖firstChi n (k+1)‖ ∧
    (3/722)*Complex.normSq (firstChi n k) ≤ dotR (firstChi n (k+1)) (firstChi n k) := by
  let i := axisCell (2*(k+1)+1)
  let j := axisCell (2*k+1)
  have z : depth j = 2*(k:ℤ)+1 := by rw [axisDepth]; omega
  have hb : Bath (Stage2.history 0) := environment.self_of_nhds.1
  have t := diagonal n (k+1) hb i (by rw [axisDepth]; omega)
  have backEq : back i = j := backOdd k
  rw [backEq] at t
  change contrast n 0 (k+1+2) i = Dynamic.gain * (firstChi n k +
    star ((Stage2.history 0 (k+2)).psi i 2)*areaDiff n 0 (k+2) j/361) ∧ _ at t
  have e : (Stage2.history 0 (k+2)).psi i 2 = (Stage2.history 0 (k+2)).psi j 2 := by
    rw [(ambient i _).2,(ambient j _).2]
  have u : Complex.normSq ((Stage2.history 0 (k+2)).psi i 2 * firstChi n k -
      areaDiff n 0 (k+2) j) ≤ 361 * Complex.normSq (firstChi n k) := by
    rw [e,wedgeLaw n k hb j z]
    unfold firstChi
    rw [sub_sub_cancel,map_mul]
    apply mul_le_mul _ _ (Complex.normSq_nonneg _) (by norm_num)
    · exact (sqCap (rimRadius n k false hb j (by omega)).2.le).trans (by norm_num)
    · unfold firstPsi firstChi at h
      rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have v : ‖(Stage2.history 0 (k+2)).chi i 2‖ ≤ 19 :=
    (hb.radius (k+2) i).2.le.trans (by norm_num)
  change ‖matterDiff n 0 (k+1+2) i‖ ≤ ‖contrast n 0 (k+1+2) i‖ ∧
    (3/722)*Complex.normSq (firstChi n k) ≤ dotR (contrast n 0 (k+1+2) i) (firstChi n k)
  rw [t.1,t.2.1]
  exact safeTurn u v

theorem chiLeads (n k : ℕ) : ‖firstPsi n k‖ ≤ ‖firstChi n k‖ := by
  induction k with
  | zero =>
    have p := (firstTransfer n 0 (axisCell 1) (axisDepth 1)).2
    change ‖matterDiff n 0 2 (axisCell 1)‖ ≤ _
    rw [matterDiff,p,sub_self,norm_zero]
    exact norm_nonneg _
  | succ k ih => exact (nextTurn n k ih).1

theorem chiSeen (n k : ℕ) (hn : 0 < n) : 0 < Complex.normSq (firstChi n k) := by
  have e : 0 < ‖firstChi n k‖ + ‖firstPsi n k‖ :=
    (atCut n k (s := 0) environment.self_of_nhds.1 hn).1
  have b := chiLeads n k
  exact Complex.normSq_pos.mpr (norm_pos_iff.mp (by linarith only [e,b]))

end LightDeflection.Marker
