import LightDeflection.EmptyProfile
import LeanMetric.Interval
noncomputable section
namespace LightDeflection.EmptyFar
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000

open LeanMetric.Interval
/-- Factor the double root at vacuum before differentiating from below. -/
def splitFactor (d : ℝ) := 1 + 6*d^3*(2-d) + 9*d^8
def upper (d : ℝ) := (2-d+3*d^5+d*Real.sqrt (splitFactor d))/2
def lower (d : ℝ) := (1-d)/upper d

theorem factorRoot (d : ℝ) (hd : 0 ≤ d) :
    fast (1-d) (3*d^5) = upper d ∧ spatial (1-d) (3*d^5) = lower d := by
  have h : disc (1-d) (3*d^5) = d^2*splitFactor d := by unfold disc splitFactor; ring
  have e : fast (1-d) (3*d^5) = upper d := by
    rw [fast,h,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hd,upper]
    ring
  exact ⟨e,by rw [spatial,e,lower]⟩

theorem upperAt : upper 0 = 1 := by norm_num [upper]
theorem upperSlope : HasDerivAt upper 0 0 := by
  have d := hasDerivAt_id' (0:ℝ)
  have g : DifferentiableAt ℝ splitFactor 0 := by unfold splitFactor; fun_prop
  have e := g.hasDerivAt.sqrt (by norm_num [splitFactor] : splitFactor 0 ≠ 0)
  have a := (((d.const_sub 2).add ((d.pow 5).const_mul 3)).add (d.mul e)).div_const 2
  norm_num [splitFactor] at a
  exact a

theorem lowerSlope : HasDerivAt lower (-1) 0 := by
  have t := ((hasDerivAt_id' (0:ℝ)).const_sub 1).div upperSlope (by rw [upperAt]; norm_num)
  simpa [upperAt] using! t

end LightDeflection.EmptyFar
