import LightDeflection.MarkerLimit
import LightDeflection.MarkerBond
noncomputable section
namespace LightDeflection.Marker
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000
open LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LightDeflection.EntranceTiming
open LightDeflection.PulseSpeed LightDeflection.Receiver

def reference (n m : ℕ) (rev : Bool) :=
  mean (demod n (fun k => (signal n rev k).chi ((testShot 76 n).station m) 0)) (76*n)

def referencePower (n m : ℕ) :=
  Complex.normSq (reference n m false - reference n m true)

theorem referenceAt (n d : ℕ) (hn : 0 < n) :
    referencePower n (d*n) = 4 * Real.sin (2*d)^2 := by
  let i := (testShot 76 n).station (d*n)
  have e : depth i = 2*↑(d*n:ℕ) := by
    unfold i
    rw [Shot.rangeLaw]
    change 0 + _ = _
    ring
  have p : phase n i = 2*d := by
    rw [phase,e,pitchStep,mesh]
    push_cast
    field_simp
  unfold i at p
  simp only [referencePower,reference,calibration,Bool.false_eq_true,ite_false,ite_true,p,
    toneDiff,sub_neg_eq_add,Receiver.chord,← two_mul]
  rw [Real.cos_two_mul (2*d)]
  linear_combination -4*Real.sin_sq_add_cos_sq (2*d)

theorem distinctReference (d : ℕ) (h : d = 1 ∨ d = 2) :
    0 < 4 * Real.sin (2*d)^2 := by
  rcases h with rfl|rfl
  · norm_num
    have h := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 2) (by linarith [Real.pi_gt_three])
    positivity
  · have h := Real.sin_pos_of_pos_of_lt_pi (show 0 < 4-Real.pi by linarith [Real.pi_lt_four])
      (by linarith [Real.pi_gt_three])
    rw [Real.sin_sub_pi] at h
    push_cast
    norm_num only [mul_one,show (2:ℝ)*2=4 by norm_num]
    have g : Real.sin 4 ≠ 0 := by linarith
    positivity

/-- Relative squared response to spatial phase reversal. Nonlinear gain can exceed one. -/
def directionalGain (n m : ℕ) (s : ℝ) :=
  Complex.normSq (response n m false s - response n m true s) / referencePower n m

theorem detectorLaw (n d : ℕ) (s : ℝ) (hn : 0 < n) (h : d = 1 ∨ d = 2) :
    Complex.normSq (factor n) * (4 * Real.sin (2*d)^2) * directionalGain n (d*n) s =
    Complex.normSq (residue n (d*n) false s - residue n (d*n) true s) := by
  have hm : 0 < d*n := Nat.mul_pos (by omega) hn
  rw [directionalGain,referenceAt n d hn,mul_assoc,mul_div_cancel₀ _ (distinctReference d h).ne',
    ← map_mul,mul_sub,responseLaw _ _ _ _ hm,responseLaw _ _ _ _ hm]

theorem measuredLimit (d : ℕ) (h : d = 1 ∨ d = 2) (s g : ℝ) :
    Tendsto (fun n => directionalGain n (d*n) s) atTop (𝓝 g) ↔
    Tendsto (fun n => Complex.normSq (residue n (d*n) false s - residue n (d*n) true s))
      atTop (𝓝 (baseline * (4 * Real.sin (2*d)^2) * g)) := by
  have b := factorLimit.mul_const (4 * Real.sin (2*d)^2)
  have p := mul_pos baselinePos (distinctReference d h)
  constructor
  · intro t
    apply (b.mul t).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact detectorLaw n d s hn h
  · intro t
    have a := t.div b p.ne'
    rw [mul_div_cancel_left₀ _ p.ne'] at a
    apply a.congr'
    filter_upwards [eventually_gt_atTop 0,b.eventually_const_lt p] with n hn hp
    simp only [Pi.div_apply]
    rw [← detectorLaw n d s hn h,mul_div_cancel_left₀ _ hp.ne']

end LightDeflection.Marker
