import LightDeflection.TransitClock
import LightDeflection.LateWeight
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanEinstein.Stage2
open scoped LeanEinstein.Stage2

def firstGap : ℝ := Wave.tick * (χref/19)

theorem firstGapPos : 0 < firstGap := by
  unfold firstGap
  change 0 < (1/19:ℝ)*(χref/19)
  norm_num

def lag (D n m : ℕ) :=
  let p := testShot D n
  pitchStep n * (stamp p m (D*n) 0 - p.time m m)

theorem lagBounds (D n m : ℕ) (hm : 0 < m) (h : m ≤ D*n) :
    0 ≤ lag D n m ∧ lag D n m ≤
      pitchStep n * ((testShot D n).time m (D*n) - (testShot D n).time m m) := by
  obtain ⟨a,b⟩ := betweenTimes (testShot D n) hm h
  have u : 0 ≤ pitchStep n := by unfold pitchStep PulseSpeed.mesh; positivity
  exact ⟨mul_nonneg u (sub_nonneg.mpr a),mul_le_mul_of_nonneg_left (sub_le_sub b (le_refl _)) u⟩

theorem onsetTime (p : Shot) (m : ℕ) : p.time m m = m * firstGap := by
  unfold Shot.time Shot.run
  rw [timeBefore _ _ _ _ _ _ (p.rangeLaw m)]
  unfold firstGap
  ring

theorem splitTime (D n : ℕ) (hn : 0 < n) :
    legTime D n = firstGap + (lag D n (2*n) - lag D n n) := by
  simp only [legTime,lag,onsetTime,Nat.cast_mul,Nat.cast_ofNat]
  linear_combination firstGap * (scaledInterval D n hn).1

def rawSpeed (D n : ℕ) := Real.sqrt 2 / legTime D n

theorem positiveLimit (D : ℕ) {δ : ℝ}
    (drift : Tendsto (fun n => lag D n (2*n) - lag D n n) atTop (𝓝 δ))
    (order : -firstGap < δ) :
    Tendsto (legTime D) atTop (𝓝 (firstGap + δ)) ∧
    (∀ᶠ n in atTop, 0 < legTime D n) ∧
    Tendsto (rawSpeed D) atTop (𝓝 (Real.sqrt 2 / (firstGap + δ))) ∧
    0 < Real.sqrt 2 / (firstGap + δ) := by
  have p : 0 < firstGap + δ := by linarith only [order]
  have h : Tendsto (legTime D) atTop (𝓝 (firstGap + δ)) := by
    apply (drift.const_add firstGap).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact (splitTime D n hn).symm
  exact ⟨h,h.eventually (lt_mem_nhds p),tendsto_const_nhds.div h p.ne',by positivity⟩

end LightDeflection.Receiver
