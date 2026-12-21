import LightDeflection.JointRatio
noncomputable section
namespace LightDeflection.Joint
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000
open LightDeflection.Dynamic.Flyby LightDeflection.Matter

/- Any specified comparison filter. Its physical ordering and the
identification of the measured signals must be established separately. -/
variable {ι : Type} {F : Filter ι} (a : ι → Sample) (ω : ι → ℝ)
  (strength : ι → ℝ) {K : ℝ}

def discrepancy (c : ℝ) (i : ι) := strength i * deriv
  (fun s => lightSignal (a i) s - c * matterSignal (a i) s) 0

theorem reducedComparison (c : ℝ)
    (cal : Tendsto (fun i => strength i * material (a i)) F (𝓝 K)) :
    Tendsto (discrepancy a strength c) F (𝓝 0) ↔
      Tendsto (fun i => strength i * optical (a i) (ω i)) F (𝓝 (c*K)) := by
  have eq (i : ι) : discrepancy a strength c i =
      strength i * optical (a i) (ω i) - c*(strength i * material (a i)) := by
    unfold discrepancy
    rw [(jointSlope (a i) (ω i) c).deriv]
    ring
  constructor
  · intro u
    have t := u.add (cal.const_mul c)
    rw [zero_add] at t
    apply t.congr
    intro i
    simp only [eq,sub_add_cancel]
  · intro u
    have t := u.sub (cal.const_mul c)
    rw [sub_self] at t
    exact t.congr fun i => (eq i).symm

/-- Only one signed discrepancy needs estimating once the positive
calibration exists. No fitted constant occurs in either evolution. -/
theorem ratioLimit (c : ℝ)
    (cal : Tendsto (fun i => strength i * material (a i)) F (𝓝 K)) (k : 0 < K)
    (cancel : Tendsto (discrepancy a strength c) F (𝓝 0)) :
    Tendsto (fun i => optical (a i) (ω i) / material (a i)) F (𝓝 c) := by
  have t := ((reducedComparison a ω strength c cal).mp cancel).div cal k.ne'
  rw [mul_div_cancel_right₀ _ k.ne'] at t
  apply t.congr'
  filter_upwards [cal.eventually_ne k.ne'] with i h
  have u := (mul_ne_zero_iff.mp h).1
  exact mul_div_mul_left _ _ u

end LightDeflection.Joint
