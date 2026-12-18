import LightDeflection.OutgoingMoment
import LightDeflection.GlobalForward
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

def linearRate (f : ℕ → ℝ) (v : ℝ) := Tendsto (fun n => f n / n) atTop (𝓝 v)

variable (j : CubicSite) (s : ℝ) (t : ℤ) (r : Coordinate) (a : Axis)

def impulseLimit (v : ℝ) :=
  Tendsto (fun n => ∑ k ∈ Finset.range n, transfer j s a k) atTop (𝓝 v)

theorem momentumLimit {v : ℝ} (h : impulseLimit j s a v) :
    Tendsto (momentum j s a) atTop (𝓝 (momentum j s a 0 + v)) := by
  unfold impulseLimit at h
  exact (tendsto_const_nhds.add h).congr' (Eventually.of_forall fun n => (globalImpulse j s a n).symm)

theorem meanMotion {p : ℝ} (h : Tendsto (momentum j s a) atTop (𝓝 p)) :
    linearRate (transportSum j s a) (2*p) := by
  have r := (h.add (h.comp (tendsto_add_atTop_nat 1))).cesaro
  simpa only [linearRate,transportSum,Function.comp_apply,div_eq_inv_mul,two_mul] using r

theorem frontRate (hm : measures r a) {v w : ℝ}
    (u : linearRate (transportSum j s a) v) (e : linearRate (correction j s t r) w) :
    linearRate (frontMoment j s t r) (v+w) := by
  unfold linearRate at *
  apply (u.add e).congr'
  exact Eventually.of_forall fun n => by dsimp only; rw [frontLaw j s t r a hm,add_div]

def bearing (n : ℕ) :=
  frontMoment j s t (inwardAxis j) n / frontMoment j s t (fromPlane t) n

/-- Ratio of the two centroid coordinates. Any common energy normalization cancels. -/
theorem bearingLimit {y p : ℝ}
    (hp : 0 < p) (inward : linearRate (frontMoment j s t (inwardAxis j)) y)
    (forward : linearRate (frontMoment j s t (fromPlane t)) p) :
    Tendsto (bearing j s t) atTop (𝓝 (y/p)) ∧
      ∀ᶠ n in atTop, 0 < frontMoment j s t (fromPlane t) n := by
  unfold linearRate at *
  constructor
  · apply (inward.div forward hp.ne').congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : (n:ℝ) ≠ 0 := by positivity
    simp only [Pi.div_apply,div_div_div_cancel_right₀ hn',bearing]
  · filter_upwards [forward.eventually (lt_mem_nhds hp)] with n hn
    exact pos_of_mul_pos_left (show 0 < frontMoment j s t (fromPlane t) n * (n:ℝ)⁻¹ by
      rwa [← div_eq_mul_inv]) (by positivity)

theorem routeB {u v c d : ℝ}
    (lat : impulseLimit j s sideways u) (fwd : impulseLimit j s alongAxis v)
    (cy : linearRate (correction j s t (inwardAxis j)) c)
    (cp : linearRate (correction j s t (fromPlane t)) d)
    (pos : 0 < 2*(momentum j s alongAxis 0 + v) + d) :
    Tendsto (bearing j s t) atTop (𝓝 ((2*u+c)/(2*(momentum j s alongAxis 0+v)+d))) ∧
      ∀ᶠ n in atTop, 0 < frontMoment j s t (fromPlane t) n := by
  have l := momentumLimit j s sideways lat
  rw [inwardImpulse j s 0,Finset.sum_range_zero,zero_add] at l
  exact bearingLimit j s t pos
    (frontRate j s t _ _ (measureInward j) (meanMotion j s _ l) cy)
    (frontRate j s t _ _ (measureDepth t) (meanMotion j s _ (momentumLimit j s _ fwd)) cp)

end LightDeflection.Dynamic.Flyby.Modes
