import LightDeflection.MarkerMean
import LightDeflection.MarkerMatch
noncomputable section
namespace LightDeflection.Marker
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000
open LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LightDeflection.EntranceTiming
open LightDeflection.PulseSpeed LightDeflection.Receiver

def record (n m : ℕ) (rev : Bool) (s : ℝ) (k : ℕ) :=
  Carrier.amp (sample n rev s) k ((testShot 76 n).station m)

def response (n m : ℕ) (rev : Bool) (s : ℝ) :=
  mean (demod n (record n m rev s)) (76*n)

def matched (n m : ℕ) :=
  ((↑(76*n:ℕ):ℝ)+1) * Complex.normSq (response n m false 0)

def rest (n m : ℕ) :=
  ∑ k ∈ Finset.range (76*n+1),
    (Complex.normSq (demod n (record n m false 0) k - response n m false 0) +
    Complex.normSq (((testShot 76 n).run (k+1)).psi ((testShot 76 n).station m) 0))

theorem reading (n m : ℕ) :
    Receiver.weight (testShot 76 n) m (76*n) 0 = matched n m + rest n m := by
  unfold matched rest response
  rw [Finset.sum_add_distrib,← add_assoc,← separate]
  simp_rw [demodPower]
  rw [← Finset.sum_add_distrib]
  rfl

theorem lower (n m : ℕ) : matched n m ≤ Receiver.weight (testShot 76 n) m (76*n) 0 := by
  rw [reading]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))

/-- Fraction of recorded two-field intensity coherent in the incident chi channel. -/
def share (n m : ℕ) := matched n m / Receiver.weight (testShot 76 n) m (76*n) 0

theorem shareBounds (n m : ℕ) (hm : 0 < m) (h : m ≤ 76*n) :
    0 ≤ share n m ∧ share n m ≤ 1 := by
  obtain ⟨a,b⟩ := passageFinite (testShot 76 n) hm h
  have p := a.trans_le b
  exact ⟨div_nonneg (mul_nonneg (by positivity) (Complex.normSq_nonneg _)) p.le,
    (div_le_one p).mpr (lower _ _)⟩

theorem lateOnly (n m : ℕ) (s : ℝ) (h : m ≤ 76*n) :
    response n m false s - response n m true s =
      (∑ k ∈ Finset.Ico (m+1) (76*n+1), spin n ^ (k+1) *
        (record n m false s (k+1) - record n m true s (k+1))) /
        ((↑(76*n:ℕ):ℂ)+1) := by
  unfold response mean demod
  rw [← sub_div,← Finset.sum_sub_distrib,
    ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ h)]
  simp_rw [← mul_sub]
  rw [Finset.sum_eq_zero (s := Finset.range (m+1)) (by
    intro k hk
    have kk := Finset.mem_range.mp hk
    let i := (testShot 76 n).station m
    have e : depth i = 2*(m:ℤ) := by unfold i; rw [Shot.rangeLaw]; change 0 + _ = _; ring
    have g := (commonLayers n s k i (by omega)).2.2
    have r : record n m false s (k+1) = record n m true s (k+1) := congrFun g 0
    rw [r,sub_self,mul_zero]),zero_add]

theorem sufficient (m : ℕ → ℕ) (r : ∀ n, n ≤ m n ∧ m n ≤ 2*n)
    (h : sustained (fun n => Complex.normSq (response n (m n) false 0))) :
    sustained (fun n => afterAt 76 n (m n)) := by
  obtain ⟨a,ap,ha⟩ := h
  refine ⟨76*a/2,by positivity,lateFloor 76 m (by decide) r (by positivity) ?_⟩
  filter_upwards [ha,eventually_gt_atTop 0] with n b hn
  have p : 0 ≤ pitchStep n := by unfold pitchStep mesh; positivity
  have e : 76 ≤ pitchStep n * ((↑(76*n:ℕ):ℝ)+1) := by
    unfold pitchStep mesh
    push_cast
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  exact (mul_le_mul e b ap.le (by positivity)).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (lower _ _) p)

end LightDeflection.Marker
