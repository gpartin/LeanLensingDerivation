import LightDeflection.SkipStart
import LightDeflection.TipPlane
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

theorem edgeLower (n t : ℕ) (hn : 0 < n) (h : t+1 ≤ 2*n) :
    let z : ℤ := 2*((t+1:ℕ):ℤ)
    Complex.normSq (leadC (testShot 76 n) t)/5 ≤ boundary n (t+1) z := by
  intro z
  let p := testShot 76 n
  obtain ⟨a,b,c⟩ := beforeTip n t hn
  have e : valueAt n (t+1) (z-2) = leadC p t := c.trans (tipValue n t (by omega))
  have f : valueAt n (t+2) z = leadC p (t+1) := tipValue n (t+1) h
  have u : valueAt n (t+1) z = 0 := a
  have v : valueAt n (t+1) (z-1) = 0 := b
  have d (x : ℂ) : dotR x 0 = 0 := by simp [dotR]
  simp only [boundary,edgeAt,edgeTerm,e,f,u,v,d,map_zero]
  change Complex.normSq (leadC p t)/5 ≤ _
  linarith only [frontDrop p t,firstTurn p t,Complex.normSq_nonneg (leadC p t),
    Complex.normSq_nonneg (valueAt n (t+2) (z-1)),Complex.normSq_nonneg (valueAt n (t+2) (z-2))]

theorem contactFlow (n t : ℕ) (hn : 0 < n) (lo : 1 ≤ t) (hi : t+1 ≤ 2*n) :
    let z : ℤ := 2*((t+1:ℕ):ℤ)
    0 < netCut n (t+1) z ∧ (∑ k ∈ Finset.range (t+1), direct n k z) = 0 := by
  intro z
  have e := directQuiet n (t+1) hn
  have w := directSum n (t+1) z
  rw [e,other,skipStart n _ hn (by omega),startBoundary n _ (by omega)] at w
  have d : Complex.normSq (leadC (testShot 76 n) t)/5 ≤ boundary n (t+1) z := edgeLower n t hn hi
  refine ⟨?_,e⟩
  linarith only [w,d,frontNonzero (testShot 76 n) t,Complex.normSq_nonneg (valueAt n (t+2) (z-1))]

end LightDeflection.Receiver
