import LightDeflection.BudgetSum
noncomputable section
namespace LightDeflection.Receiver
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000
open LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LightDeflection.EntranceTiming
open LightDeflection.PulseSpeed

theorem storedFade (d : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)*storedCost (pitchStep n) d) atTop (𝓝 0) := by
  simpa [storedCost,← mul_div_assoc,mul_add] using
    ((costFade d).add (costFade (-d))).div_const 4

theorem forwardFade (d : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)*forwardCost (pitchStep n) d) atTop (𝓝 0) := by
  simpa [forwardCost,← mul_div_assoc,mul_sub] using
    ((costFade (-d)).sub (costFade d)).div_const 2

theorem unitFade :
    Tendsto (fun n : ℕ => (n:ℝ)*unitCost (pitchStep n)) atTop (𝓝 0) := by
  have t := ((((costFade 0).const_mul (337/2)).add ((storedFade 0).const_mul 6)).add
    ((storedFade 1).const_mul 16)).add ((storedFade 2).const_mul 2)
  simp only [mul_zero,add_zero] at t
  apply t.congr
  intro n
  unfold unitCost
  ring

theorem upstreamFade : Tendsto (fun n => netCut n (76*n) (upstreamCut (76*n))) atTop (𝓝 0) := by
  have t := (((forwardFade 1).const_mul 8).add ((forwardFade 2).const_mul 2)).const_mul 76
  simp only [mul_zero,add_zero] at t
  apply t.congr
  intro n
  rw [cleanEntry,inputRate]
  push_cast
  ring

theorem unscale {f : ℕ → ℝ} (h : Tendsto (fun n : ℕ => (n:ℝ)*f n) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  have t := (meshSmall.mono_right nhdsWithin_le_nhds).mul h
  rw [mul_zero] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp [mesh,show (n:ℝ) ≠ 0 by positivity]

theorem availableLimit : Tendsto (fun n => available n (76*n)) atTop (𝓝 10) := by
  have a := unscale unitFade
  have b := unscale (storedFade 1)
  have c := unscale (storedFade 2)
  have t := upstreamFade.add (((((unitFade.const_mul 152).add (a.const_mul 4)).add_const 10).sub
    (b.const_mul 8)).sub (c.const_mul 2))
  simp only [mul_zero,add_zero,zero_add,sub_zero] at t
  apply t.congr
  intro n
  rw [cleanEntry,available,launchedStore]
  push_cast
  ring

end LightDeflection.Receiver
