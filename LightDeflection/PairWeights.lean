import LightDeflection.PairEnd
noncomputable section
namespace LightDeflection.Marker
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000
open LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LightDeflection.EntranceTiming
open LightDeflection.PulseSpeed LightDeflection.Receiver

/-- One complex coefficient per force, including the final reading. -/
def coefficient (n N j : ℕ) :=
  (∑ k ∈ Finset.Ico (j+1) (N+1), kernel n N k) * spin n^(j+1)

theorem weightLaw (n N : ℕ) (f : ℕ → ℂ) :
    fromForces n N f = ∑ j ∈ Finset.range N, coefficient n N j * f j := by
  have row (k : ℕ) (hk : k ∈ Finset.range (N+1)) :
      kernel n N k * track (star (spin n)) f k =
        ∑ j ∈ Finset.range N, if j < k then
          kernel n N k * (spin n^(j+1) * f j) else 0 := by
    have h := Finset.mem_range.mp hk
    rw [← Finset.sum_filter,show (Finset.range N).filter (fun j => j < k) = Finset.range k by
      ext j; simp; omega]
    simp only [track,star_star,Finset.mul_sum]
  rw [fromForces,Finset.sum_congr rfl row,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_filter,show (Finset.range (N+1)).filter (fun k => j < k) =
      Finset.Ico (j+1) (N+1) by ext k; simp; omega,← Finset.sum_mul,coefficient,mul_assoc]

def lateSum (n m : ℕ) (s : ℝ) :=
  ∑ j ∈ Finset.Ico m (76*n), coefficient n (76*n) j * delta n m s j

theorem lateForce (n m : ℕ) (s : ℝ) (hm : 0 < m) :
    residue n m false s - residue n m true s = lateSum n m s := by
  rw [paired _ _ _ hm,weightLaw,lateSum]
  by_cases h : m ≤ 76*n
  · rw [← Finset.sum_range_add_sum_Ico _ h,Finset.sum_eq_zero (s := Finset.range m)
      (fun j hj => by rw [zeroPrefix n m s j (Finset.mem_range.mp hj),mul_zero]),zero_add]
  · rw [Finset.Ico_eq_empty_of_le (by omega : 76*n ≤ m),Finset.sum_empty]
    exact Finset.sum_eq_zero fun j hj => by
      rw [zeroPrefix n m s j ((Finset.mem_range.mp hj).trans (by omega)),mul_zero]

theorem calibrated (d : ℕ) (h : d = 1 ∨ d = 2) (s g : ℝ) :
    Tendsto (fun n => directionalGain n (d*n) s) atTop (𝓝 g) ↔
    Tendsto (fun n => Complex.normSq (lateSum n (d*n) s))
      atTop (𝓝 (baseline * (4 * Real.sin (2*d)^2) * g)) := by
  rw [measuredLimit d h s g]
  apply tendsto_congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [lateForce n (d*n) s (Nat.mul_pos (by omega) hn)]

theorem coefficientBound (n N j : ℕ) :
    ‖coefficient n N j‖ ≤ 2 * ((N-j:ℕ):ℝ) := by
  have u : ‖spin n‖ = 1 := by
    have t := LeanMetric.norm_unit (spinUnit n)
    rw [Complex.normSq_eq_norm_sq] at t
    nlinarith [norm_nonneg (spin n)]
  have b (k : ℕ) : ‖kernel n N k‖ ≤ 2 := by
    rw [kernel,norm_mul,u,one_mul]
    apply (norm_sub_le _ _).trans
    rw [norm_one,norm_pow,norm_pow,u,one_pow,one_pow]
    norm_num
  rw [coefficient,norm_mul,norm_pow,u,one_pow,mul_one]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (s := Finset.Ico (j+1) (N+1))
    (fun k _ => b k)).trans
  simp only [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.add_sub_add_right]
  exact le_of_eq (mul_comm _ _)

def upper (n m : ℕ) (s : ℝ) :=
  ∑ j ∈ Finset.Ico m (76*n), 2 * ((76*n-j:ℕ):ℝ) * ‖delta n m s j‖

theorem lateBound (n m : ℕ) (s : ℝ) : ‖lateSum n m s‖ ≤ upper n m s := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (coefficientBound _ _ _) (norm_nonneg _)

theorem noGain (d : ℕ) (hd : d = 1 ∨ d = 2) (s : ℝ)
    (h : Tendsto (fun n => upper n (d*n) s) atTop (𝓝 0)) :
    Tendsto (fun n => directionalGain n (d*n) s) atTop (𝓝 0) := by
  rw [calibrated d hd s 0,mul_zero]
  have t := squeeze_zero (fun n => norm_nonneg (lateSum n (d*n) s))
    (fun n => lateBound n (d*n) s) h
  simpa only [Complex.normSq_eq_norm_sq,zero_pow (by decide : 2 ≠ 0)] using t.pow 2

end LightDeflection.Marker
