import LightDeflection.SignScore
noncomputable section
namespace LightDeflection.Interference
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance LeanMetric
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming LightDeflection.PulseSpeed LightDeflection.Receiver
open LightDeflection.Marker LightDeflection.MaxwellReuse
set_option maxHeartbeats 1200000

theorem stationDiff (n m : ℕ) :
    Marker.delta n m 0 m = Marker.contrast n 0 (m+2) (site n m) := by
  obtain ⟨a,b⟩ := commonLayers n 0 m (site n m) (by rw [siteDepth])
  rw [Marker.delta,inputs,inputs,← driveEq,← driveEq]
  unfold restoringInput Marker.record Marker.contrast Carrier.amp
  unfold site at a b ⊢
  rw [a.2,b.2]
  ring

def coupling (n k : ℕ) :=
  star (massAxis k) * areaDiff n 0 (k+2) (site n k) / 361

theorem farSplit (n k : ℕ) (h : k+1 ≤ 2*n) :
    farInput n k = Marker.delta n k 0 k + coupling n k := by
  have p := stationAxes n k h
  have q := (commonLayers n 0 (k+1) (site n (k+1)) (by rw [siteDepth])).2
  have b : back (site n (k+1)) = site n k := backStation _ _
  rw [stationDiff]
  dsimp only [farInput]
  rw [b]
  simp only [diffPull,pullC,adj,← q.1,p.1,p.2,Marker.contrast,Carrier.amp,coupling,areaDiff]
  simp
  ring

theorem stationRecurrence (n k : ℕ) (h : k+1 ≤ 2*n) :
    Marker.delta n (k+1) 0 (k+1) =
      8 * firstChi n (k+1) + Dynamic.gain * (Marker.delta n k 0 k + coupling n k) := by
  rw [stationStart n k h,farSplit n k h]

theorem startNorm (n : ℕ) (rev : Bool) (j : CubicSite) :
    ‖(sample n rev 0 1).chi j 0‖ ≤ 1 := by
  change ‖Carrier.amp (sample n rev 0) 1 j‖ ≤ 1
  rw [initialAmp n 1 (.inr rfl)]
  split
  · exact (timesUnit (x := Receiver.tone _) (by
      unfold LeanMetric.unit
      rw [mul_comm]
      exact (Complex.mul_conj _).trans (by rw [toneUnit,Complex.ofReal_one]))).le
  · norm_num

theorem launchBound (n : ℕ) : ‖Marker.delta n 0 0 0‖ ≤ 1 := by
  let i := site n 0
  let x := sample n false 0 1
  let y := sample n true 0 1
  have z : depth i = 0 := by rw [siteDepth];norm_num
  have a : same x y i := (commonLayers n 0 0 i (by omega)).2
  have q : x.psi i = 0 := by
    simp [x,Marker.sample,releaseWave,cross,evolve,Dynamic.join,z,truncateWave]
  have b (j) : ‖diffPull x y i j‖ ≤ 2 := by
    have d : diffPull x y i j = x.chi j 0 - y.chi j 0 := by
      simp [diffPull,pullC,adj,← a.1,q]
    rw [d]
    apply (norm_sub_le _ _).trans
    exact (add_le_add (startNorm n false j) (startNorm n true j)).trans (by norm_num)
  change ‖Marker.drive n x i - Marker.drive n y i‖ ≤ 1
  rw [commonDrive _ _ _ _ a,norm_mul,gainNorm]
  have t : ‖∑ d, (c19Weight d:ℂ) * diffPull x y i (nb i d)‖ ≤ 24*2 := by
    rw [← Carrier.total,Finset.sum_mul]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro d _
    have u : 0 ≤ c19Weight d := by unfold c19Weight; split <;> norm_num
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg u]
    exact mul_le_mul_of_nonneg_left (b _) u
  linarith only [t]

/-- Part carried down the even-depth chain by repeated area inputs. -/
def carry (n : ℕ) : ℕ → ℂ
  | 0 => 0
  | k+1 => Dynamic.gain * (carry n k + coupling n k)

theorem carryError (n m : ℕ) (hn : 0 < n) (h : m ≤ 2*n) :
    ‖Marker.delta n m 0 m - carry n m‖ ≤ (1/10:ℝ)^m := by
  induction m with
  | zero => rw [carry,sub_zero,pow_zero]; exact launchBound n
  | succ k ih =>
    have l : ‖firstChi n (k+1)‖ ≤ (1/10:ℝ)^k * (4/361)/26 := by
      have z := (atCut n (k+1) (s := 0) environment.self_of_nhds.1 hn).2
      have a : ‖firstChi n (k+1)‖ ≤ leadingGap n 0 (k+1) :=
        le_add_of_nonneg_right (norm_nonneg (firstPsi n (k+1)))
      have b : (1:ℝ) ≤ n := by exact_mod_cast hn
      have c := mul_le_mul_of_nonneg_right b ((norm_nonneg _).trans a)
      rw [pow_succ] at z
      linarith only [a,c,z,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/26)
        (by norm_num : (1/26:ℝ) ≤ 1/10) k]
    rw [stationRecurrence _ _ h,carry,show 8 * firstChi n (k+1) +
      Dynamic.gain * (Marker.delta n k 0 k + coupling n k) -
      Dynamic.gain * (carry n k + coupling n k) = 8 * firstChi n (k+1) +
      Dynamic.gain * (Marker.delta n k 0 k - carry n k) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,gainNorm,show ‖(8:ℂ)‖=8 by norm_num,pow_succ]
    linarith only [l,ih (by omega),show 0 ≤ (1/10:ℝ)^k by positivity]


def reduced (n m : ℕ) :=
  Marker.coefficient n (76*n) m * carry n m +
    ∑ j ∈ Finset.Ico (m+1) (76*n), Marker.coefficient n (76*n) j * Marker.delta n m 0 j

theorem reductionBound (n m : ℕ) (hn : 0 < n) (r : n ≤ m ∧ m ≤ 2*n) :
    ‖Marker.lateSum n m 0 - reduced n m‖ ≤ 152*((n:ℝ)*(1/10:ℝ)^n) := by
  rw [Marker.lateSum,reduced,Finset.sum_eq_sum_Ico_succ_bot (by omega : m < 76*n),
    add_sub_add_right_eq_sub,← mul_sub,norm_mul]
  have a : ‖Marker.coefficient n (76*n) m‖ ≤ 152*(n:ℝ) := by
    apply (coefficientBound _ _ _).trans
    have t : ((76*n-m:ℕ):ℝ) ≤ ((76*n:ℕ):ℝ) := by exact_mod_cast Nat.sub_le (76*n) m
    push_cast at t
    linarith
  have b := (carryError n m hn r.2).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) r.1)
  rw [← mul_assoc]
  exact mul_le_mul a b (norm_nonneg _) (by positivity)

theorem reductionLimit (m : ℕ → ℕ) (r : ∀ n, n ≤ m n ∧ m n ≤ 2*n) :
    Tendsto (fun n => Marker.lateSum n (m n) 0 - reduced n (m n)) atTop (𝓝 0) := by
  have t := (tendsto_pow_const_mul_const_pow_of_lt_one 1
    (by norm_num : (0:ℝ) ≤ 1/10) (by norm_num)).const_mul 152
  simp only [pow_one,mul_zero] at t
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
  · exact Eventually.of_forall (fun _ => norm_nonneg _)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact reductionBound n (m n) hn (r n)

theorem contrastSurvival (m : ℕ → ℕ) (r : ∀ n, n ≤ m n ∧ m n ≤ 2*n) :
    sustained (fun n => Complex.normSq (Marker.response n (m n) false 0 - Marker.response n (m n) true 0)) ↔
    sustained (fun n => Complex.normSq (reduced n (m n))) := by
  rw [contrastTest _ r]
  have stable (x y : ℕ → ℂ) (h : Tendsto (fun n => x n - y n) atTop (𝓝 0))
      (hx : sustained (fun n => Complex.normSq (x n))) :
      sustained (fun n => Complex.normSq (y n)) := by
    obtain ⟨a,p,b⟩ := hx
    have t := (h.norm.pow 2)
    simp only [norm_zero,zero_pow (by decide : 2 ≠ 0)] at t
    refine ⟨a/4,by positivity,?_⟩
    filter_upwards [b,t.eventually_lt_const (show 0 < a/4 by positivity)] with n v u
    have q := norm_sub_norm_le (x n) (y n)
    have s := pow_le_pow_left₀ (norm_nonneg (x n))
      (show ‖x n‖ ≤ ‖x n - y n‖ + ‖y n‖ by linarith only [q]) 2
    rw [Complex.normSq_eq_norm_sq] at v ⊢
    linarith only [s,v,u,sq_nonneg (‖x n - y n‖ - ‖y n‖)]
  have e : Tendsto (fun n => (residue n (m n) false 0 - residue n (m n) true 0) -
      reduced n (m n)) atTop (𝓝 0) := by
    apply (reductionLimit m r).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [lateForce n (m n) 0 (hn.trans_le (r n).1)]
  exact ⟨stable _ _ e,stable _ _ (by simpa only [Pi.neg_def,neg_sub,neg_zero] using e.neg)⟩

end LightDeflection.Interference
