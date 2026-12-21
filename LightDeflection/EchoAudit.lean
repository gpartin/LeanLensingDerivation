import LightDeflection.StandardLimit
import LightDeflection.BodyCore

noncomputable section
namespace LightDeflection.Shortcuts
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LightDeflection.Dynamic LightDeflection.Matter

/-- One half of a round trip. The correction may depend on source strength
and range. Its first variation must be static for the rest shortcut. -/
def echo (c : ℝ) (d : ℝ → ℝ → ℝ) (s r : ℝ) := r/c + s*d s r

theorem echoSlope {c r u : ℝ} {d : ℝ → ℝ → ℝ} {x : ℝ → ℝ}
    (hx : HasDerivAt x u 0) (hr : x 0 = r)
    (hd : ContinuousAt (fun s => d s (x s)) 0) :
    HasDerivAt (fun s => echo c d s (x s)) (u/c + d 0 r) 0 := by
  have p : HasDerivAt (fun s => s*d s (x s)) (d 0 r) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    apply (show Tendsto (fun s => d s (x s)) (𝓝[≠] 0) (𝓝 (d 0 r)) from
      hr ▸ hd.continuousWithinAt.tendsto).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have z : s ≠ 0 := hs
    simp [smul_eq_mul,z]
  exact (hx.div_const c).add p

def reading (x : ℝ → ℕ → ℝ) (n : ℕ) (tick : ℝ → ℝ) (s : ℝ) :=
  (x s (n+2)-2*x s (n+1)+x s n)/(tick s)^2

/-- Includes an arbitrary differentiable common duration per sample.
No source derivative of the clock survives a coasting baseline. A static range correction still contributes a second difference. -/
theorem echoAcceleration (c : ℝ) (d : ℝ → ℝ → ℝ)
    (x : ℝ → ℕ → ℝ) (u : ℕ → ℝ) (n : ℕ) (tick : ℝ → ℝ)
    (ht : DifferentiableAt ℝ tick 0) (nz : tick 0 ≠ 0)
    (hx : ∀ k ≤ 2, HasDerivAt (fun s => x s (n+k)) (u (n+k)) 0)
    (coast : x 0 (n+2)-2*x 0 (n+1)+x 0 n = 0)
    (hd : ∀ k ≤ 2, ContinuousAt (fun s => d s (x s (n+k))) 0) :
    HasDerivAt (reading (fun s j => echo c d s (x s j)) n tick)
      (((u (n+2)-2*u (n+1)+u n)/(tick 0)^2)/c +
       (d 0 (x 0 (n+2))-2*d 0 (x 0 (n+1))+d 0 (x 0 n))/(tick 0)^2) 0 := by
  have t (k : ℕ) (hk : k ≤ 2) := echoSlope (c:=c) (d:=d) (x:=fun s => x s (n+k))
    (hx k hk) rfl (hd k hk)
  have h := (((t 2 le_rfl).sub ((t 1 (by decide)).const_mul 2)).add (t 0 (by decide))).div
    (ht.hasDerivAt.pow 2) (pow_ne_zero 2 nz)
  convert h using 1
  · rfl
  · simp only [Pi.pow_apply,Pi.sub_apply,Pi.add_apply,echo, zero_mul,add_zero]
    rw [show x 0 (n+2)/c-2*(x 0 (n+1)/c)+x 0 n/c=0 by
      rw [show x 0 (n+2)=2*x 0 (n+1)-x 0 n by linarith]; ring]
    field_simp
    ring

/-- A common constant conversion commutes with the native finite readout. -/
theorem echoNative (x : ℕ → ℝ) (c : ℝ) (n : ℕ) :
    accel (fun k => x k / c) n = accel x n / c := by
  unfold accel
  ring

/-- Time units remove absolute length calibration. The physical speed
used by the mass convention and the actual ranging speed must agree. -/
theorem speedBias (r b A T c v : ℝ) (hc : 0 < c) (hv : 0 < v) :
    ((b/v)*T / ((r/v)^2*(A/v))) =
      (v/c)^2 * (b*T/(r^2/c^2*A)) := by
  by_cases h : r = 0
  · simp [h]
  by_cases a : A = 0
  · simp [a]
  field_simp

theorem commonLimits {X Y : ℕ → ℝ} {K L c : ℝ} (hc : 0 < c) (hk : 0 < K)
    (hX : Tendsto X atTop (𝓝 K)) (hY : Tendsto Y atTop (𝓝 L))
    {e f : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun j => (Y j / c + f j) / (X j / c + e j))
      atTop (𝓝 (L/K)) := by
  have p := ((hY.div_const c).add hf).div ((hX.div_const c).add he)
    (by simpa using (div_pos hk hc).ne')
  simpa [div_div_div_cancel_right₀ hc.ne'] using! p

/-- The static delay cancels exactly at rest and in the slow limit with
a nonshrinking physical sampling window. -/
theorem slowDelay {g : ℝ → ℝ} {r h : ℝ} (hg : ContinuousAt g r)
    (_hh : h ≠ 0) :
    Tendsto (fun v => (g (r+v*h) - 2*g r + g (r-v*h))/h^2) (𝓝 (0:ℝ)) (𝓝 0) := by
  have id0 : Tendsto (fun v : ℝ => v) (𝓝 0) (𝓝 0) := tendsto_id
  have a : Tendsto (fun v => r+v*h) (𝓝 (0:ℝ)) (𝓝 r) := by
    simpa using (id0.mul_const h).const_add r
  have b : Tendsto (fun v => r-v*h) (𝓝 (0:ℝ)) (𝓝 r) := by
    simpa using (id0.mul_const h).const_sub r
  have e := (((hg.tendsto.comp a).sub_const (2*g r)).add (hg.tendsto.comp b)).div_const (h^2)
  rw [show (g r - 2*g r + g r)/h^2 = 0 by ring] at e
  exact e

theorem residualExample (r v h : ℝ) (hh : h ≠ 0) :
    ((r+v*h)^2 - 2*r^2 + (r-v*h)^2)/h^2 = 2*v^2 := by
  field_simp
  ring

/-- A direct timing test. A and T are the weak derivatives at the
fixed physical geometry. R is half the reference round-trip time at r.
The error in the timing needs to be sublinear, not absolutely small. -/
theorem timedComparison (r b A T R : ℕ → ℝ) {K L c : ℝ}
    (hc : 0 < c) (hk : 0 < K)
    (hr : Tendsto r atTop atTop) (hb : Tendsto b atTop atTop)
    (timing : Tendsto (fun n => R n / r n) atTop (𝓝 (1/c)))
    (matter : Tendsto (fun n => (r n)^2/c^2*A n) atTop (𝓝 K))
    (light : Tendsto (fun n => b n*T n) atTop (𝓝 L)) :
    Tendsto (fun n => T n / ((A n / b n) * R n^2)) atTop (𝓝 (L/K)) := by
  have h : Tendsto (fun n => (c*(R n / r n))^2) atTop (𝓝 1) := by
    simpa [hc.ne'] using (timing.const_mul c).pow 2
  have k : Tendsto (fun n => R n^2 * A n) atTop (𝓝 K) := by
    rw [← one_mul K]
    apply (h.mul matter).congr'
    filter_upwards [hr.eventually (eventually_gt_atTop 0)] with n rn
    field_simp
  apply (light.div k hk.ne').congr'
  filter_upwards [hb.eventually (eventually_gt_atTop 0)] with n bn
  dsimp
  rw [div_mul_eq_mul_div,div_div_eq_mul_div]
  ring

end LightDeflection.Shortcuts
