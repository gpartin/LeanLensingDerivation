import LightDeflection.GlobalBearing
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (j : CubicSite) (s : ℝ) (cut : ℕ → ℤ)

def beamMoment (r : Coordinate) (n : ℕ) := frontMoment j s (cut n) r n
def remaining (r : Coordinate) (n : ℕ) := correction j s (cut n) r n

def heading (n : ℕ) := beamMoment j s cut (inwardAxis j) n / beamMoment j s cut (ahead j) n

/-- The lateral target is a signed sum of native transfers, work and
the omitted moment. No initial lateral momentum term survives. -/
theorem directLateral (n : ℕ) :
    beamMoment j s cut (inwardAxis j) n =
      (∑ k ∈ Finset.range n, (2 * ((n:ℝ)-k) - 1) * transfer j s sideways k) +
      remaining j s cut (inwardAxis j) n := by
  rw [beamMoment,frontLaw j s _ _ _ (measureInward j),weightedTransfer,inwardImpulse j s 0,
    Finset.sum_range_zero,mul_zero,zero_add]
  rfl

theorem movingRate (r : Coordinate) (a : Axis) (h : measures r a) {p c : ℝ}
    (u : linearRate (transportSum j s a) p) (e : linearRate (remaining j s cut r) c) :
    linearRate (beamMoment j s cut r) (p+c) := by
  unfold linearRate at *
  apply (u.add e).congr
  intro n
  simp only [beamMoment,frontLaw j s _ _ _ h,remaining,add_div]

theorem movingLimit {y p : ℝ}
    (hy : linearRate (beamMoment j s cut (inwardAxis j)) y)
    (hp : linearRate (beamMoment j s cut (ahead j)) p) (pos : 0 < p) :
    Tendsto (heading j s cut) atTop (𝓝 (y/p)) ∧
      (0 < y ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ε ≤ heading j s cut n) := by
  unfold linearRate at *
  have lim : Tendsto (heading j s cut) atTop (𝓝 (y/p)) := by
    apply (hy.div hp pos.ne').congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : (n:ℝ) ≠ 0 := by positivity
    simp only [Pi.div_apply,div_div_div_cancel_right₀ hn',heading]
  refine ⟨lim,?_,?_⟩
  · intro h
    have z := div_pos h pos
    exact ⟨y/p/2,by linarith, (lim.eventually (lt_mem_nhds
      (show y/p/2 < y/p by linarith))).mono fun _ hn => le_of_lt hn⟩
  · rintro ⟨ε,hε,ev⟩
    exact (div_pos_iff_of_pos_right pos).mp (lt_of_lt_of_le hε (ge_of_tendsto lim ev))

theorem impulseHeading {u v c d : ℝ}
    (lat : impulseLimit j s sideways u) (fwd : impulseLimit j s alongAxis v)
    (cy : linearRate (remaining j s cut (inwardAxis j)) c)
    (cp : linearRate (remaining j s cut (ahead j)) d)
    (pos : 0 < 2*(momentum j s alongAxis 0 + v) + d) :
    Tendsto (heading j s cut) atTop (𝓝 ((2*u+c)/(2*(momentum j s alongAxis 0+v)+d))) ∧
      (0 < 2*u+c ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ε ≤ heading j s cut n) := by
  have l := momentumLimit j s sideways lat
  rw [inwardImpulse j s 0,Finset.sum_range_zero,zero_add] at l
  exact movingLimit j s cut
    (movingRate j s cut _ _ (measureInward j) (meanMotion j s _ l) cy)
    (movingRate j s cut _ _ (measureAhead j) (meanMotion j s _ (momentumLimit j s _ fwd)) cp) pos

end LightDeflection.Dynamic.Flyby.Modes
