import LightDeflection.FloorSwing
import LightDeflection.FloorFront
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

/-- A sum of prefix balances, not a second stream of input energy. -/
def workMean (n m : ℕ) := pitchStep n *
  ∑ k ∈ Finset.range (76*n+1), (springTo n (2*m) k - takenTo n (2*m) k)

theorem meanExact (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    workMean n m = pitchStep n * sumMotion n (2*m) (76*n) := by
  simp_rw [workMean,payPrefix n (2*m) _ hn (by omega)]
  rfl

theorem observedBound (n m N : ℕ) (hn : 0 < n) (hm : 0 < m) :
    sumMotion n (2*m) N ≤ 722 * ∑ k ∈ Finset.range (N+1), linePower n m k := by
  have p (k : ℕ) : 0 ≤ linePower n m k :=
    add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have q (k : ℕ) : motionAt n (2*m) (k+1) ≤
      361 * (linePower n m k + linePower n m (k+1)) := by
    rw [← pairedReading]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)))
  have h := Finset.sum_le_sum (s:=Finset.range N) (fun k _ => q k)
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at h
  have a := Finset.sum_range_sub (motionAt n (2*m)) N
  rw [Finset.sum_sub_distrib,stillMotion n (2*m) 0 hn (by omega)] at a
  have b := Finset.sum_range_sub (linePower n m) N
  rw [Finset.sum_sub_distrib] at b
  rw [sumMotion,Finset.sum_range_succ,Finset.sum_range_succ]
  linarith only [a,b,h,p 0,p N]

theorem meanBounds (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (r : m ≤ 2*n) :
    0 ≤ workMean n m ∧ workMean n m ≤ 722 * collectedAt 76 n m := by
  rw [meanExact _ _ hn hm,collectedAt,(stationReduction 76 n m r).1,lineWeight]
  have p : 0 ≤ pitchStep n := by unfold pitchStep PulseSpeed.mesh; positivity
  refine ⟨mul_nonneg p (Finset.sum_nonneg fun _ _ => motionPos ..),?_⟩
  rw [mul_left_comm (722:ℝ)]
  exact mul_le_mul_of_nonneg_left (observedBound _ _ _ hn hm) p

end LightDeflection.Receiver
