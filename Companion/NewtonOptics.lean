import LightDeflection.ClockBend
import LeanNewtonDerivation.Adjacent

/- Local Newton input verified by check_newton_optics.py. -/
noncomputable section
namespace LightDeflection.ClockBend
open Filter Topology LeanEinstein LightDeflection.Joint LightDeflection.SharedShear

theorem radialClockBridge :
    Tendsto (fun n : ℕ => (n:ℝ)^2 *
      (Matter.dclock (Release.radial n) - Matter.dclock (Release.radial (n+1))))
      atTop (𝓝 (mu / Real.sqrt 2)) := by
  have t := LeanNewton.adjacent_clock 0
  have h : LeanNewton.coupling * LeanNewton.sourceMass = mu := by
    unfold LeanNewton.coupling LeanNewton.sourceMass mu
    ring
  rw [h] at t
  apply t.congr
  intro n
  rw [((Stage2.measured_point_response 0).2.1 _).deriv,((Stage2.measured_point_response 0).2.1 _).deriv]
  rfl

theorem measuredScale : Tendsto scaleAt atTop (𝓝 limitScale) := by
  have z : Tendsto (fun m : ℕ => (1:ℝ) + (m:ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).add
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop)
  have t := z.mul (radialClockBridge.const_mul factor)
  rw [one_mul] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  simp only [scaleAt,spinLaw]
  have hn : (0:ℝ) < m := by exact_mod_cast hm
  field_simp
  ring

/-- Actual optically scaled reading. The sign of the remaining force
is kept. Neither a geodesic nor an assumed value of the angle is used. -/
theorem opticalLimit {ι : Type} {l : Filter ι} {p : ι → Sample} {mesh index : ι → ℕ}
    (ha : ∀ᶠ i in l, Ranging.Aligned (p i) (mesh i)) (ω : ι → ℝ)
    (far : Tendsto index l atTop) {B D : ℝ}
    (signal : Tendsto (fun i => response (p i)) l (𝓝 B))
    (other : Tendsto (fun i => readout (p i) (rest (p i).x.j (index i))) l (𝓝 D)) :
    Tendsto (fun i => Release.conversion (mesh i) * optical (p i) (ω i)) l
      (𝓝 ((1 / Real.sqrt 2) * (limitScale * B + D))) :=
  transfer measuredScale ha ω far signal other

#print axioms radialClockBridge
#print axioms measuredScale
#print axioms opticalLimit
end LightDeflection.ClockBend
