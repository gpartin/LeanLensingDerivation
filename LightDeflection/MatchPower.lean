import LightDeflection.MatchDirection
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def returnCost (n m N : ℕ) :=
  ∑ k ∈ Finset.Ico (m+1) N, |picked (fromReturn n (2*m)) n k (2*m)|

theorem scoreRange (n m N : ℕ) (hn : 0 < n) (hm : 0 < m) :
    |radius0 * lateTrace n m N - springScore n m N| ≤ returnCost n m N := by
  rw [← forceTrace n m N hn hm,add_sub_cancel_left]
  exact Finset.abs_sum_le_sum_abs ..

theorem enoughDirection (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (r : m ≤ 2*n)
    (h : signTarget n m (76*n) + returnCost n m (76*n) < springScore n m (76*n)) :
    passes 76 n (2*m) := by
  rw [exactDirection n m hn hm r,forceTrace n m _ hn hm]
  linarith only [h,(abs_le.mp (scoreRange n m (76*n) hn hm)).1]

def guaranteedTrace (n m N : ℕ) :=
  max (protectedTrace n m N) ((|springScore n m N| - returnCost n m N)/radius0)

theorem matchedTrace (n m N : ℕ) (hn : 0 < n) (hm : 2 ≤ m) (h : m < N) :
    guaranteedTrace n m N ≤ |lateTrace n m N| := by
  refine max_le (sharpenTrace n m N hn hm h) ?_
  rw [div_le_iff₀ reference_data.1]
  have a := scoreRange n m N hn (by omega)
  rw [abs_sub_comm] at a
  have b := abs_sub_abs_le_abs_sub (springScore n m N) (radius0 * lateTrace n m N)
  rw [abs_mul,abs_of_pos reference_data.1] at b
  linarith only [a,b]

theorem matchedMinimum (n m : ℕ) (hn : 0 < n) (hm : 2 ≤ m) (h : m ≤ 2*n) :
    pitchStep n * (guaranteedTrace n m (76*n))^2 ≤
      lateCost n m (76*n) * afterAt 76 n m := by
  have a : 0 ≤ forcedTrace n m (76*n) := le_max_left ..
  have d : 0 ≤ protectedTrace n m (76*n) := a.trans (le_max_left ..)
  have b := pow_le_pow_left₀ (show 0 ≤ guaranteedTrace n m (76*n) from d.trans (le_max_left ..))
    (matchedTrace n m (76*n) hn hm (by omega)) 2
  rw [sq_abs] at b
  rw [afterAt,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (b.trans (traceSquare ..))
    (by unfold pitchStep PulseSpeed.mesh; positivity)

end LightDeflection.Receiver
