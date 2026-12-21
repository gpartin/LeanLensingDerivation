import LightDeflection.BandTest
import LightDeflection.StandardFrame

noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Stage2 Filter Topology
open scoped LeanEinstein.Stage2
open LightDeflection.Dynamic LightDeflection.EntranceTiming

/-- Duration on a stationary clock during a finite Maxwell shot. -/
def durationAt (p : Shot) (i : CubicSite) (s : ℝ) (N : ℕ) :=
  watch (packet p.a p.e p.F (depth p.j) s) i N

/-- The exact correction for all samples beginning with the first layer
which may be disturbed. This uses the evolved chi field. -/
def clockChange (p : Shot) (i : CubicSite) (s : ℝ) (m N : ℕ) :=
  Wave.tick * ∑ k ∈ Finset.Ico m N,
    (tickRate (packet p.a p.e p.F (depth p.j) s) (k+1) i - rad s i/19)

theorem cleanTicks (p : Shot) (i : CubicSite) (m : ℕ)
    (quiet : depth p.j + 2*(m:ℤ) ≤ depth i) :
    ∀ᶠ s : ℝ in 𝓝 0, durationAt p i s m = Wave.tick * m * (rad s i/19) := by
  filter_upwards [beforeArrival p.a p.e p.F (depth p.j)] with s h
  have e : ∑ k ∈ Finset.range m, tickRate (packet p.a p.e p.F (depth p.j) s) (k+1) i =
      ∑ _k ∈ Finset.range m, (rad s i/19) := by
    apply Finset.sum_congr rfl
    intro k hk
    have := Finset.mem_range.mp hk
    exact h k i (by omega)
  rw [durationAt,watch,e]
  simp [mul_assoc]

theorem clockSplit (p : Shot) (i : CubicSite) (m : ℕ)
    (quiet : depth p.j + 2*(m:ℤ) ≤ depth i) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ N, m ≤ N →
    durationAt p i s N = Wave.tick * N * (rad s i/19) + clockChange p i s m N := by
  filter_upwards [cleanTicks p i m quiet] with s h
  intro N hn
  unfold durationAt watch at *
  rw [clockChange,Finset.sum_Ico_eq_sub _ hn, Finset.sum_sub_distrib,Finset.sum_sub_distrib]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  linear_combination h

theorem clockRatio (p : Shot) (i : CubicSite) {m : ℕ} (hm : 0 < m)
    (quiet : depth p.j + 2*(m:ℤ) ≤ depth i) :
    ∀ᶠ s : ℝ in 𝓝 0, durationAt p i s m / durationAt p i 0 m = 1 - relativeDent s 0 i := by
  have h := cleanTicks p i m quiet
  filter_upwards [h,point_histories] with s f g
  have t : Wave.tick * (m:ℝ) ≠ 0 := by
    change 1/19*(m:ℝ) ≠ 0
    positivity
  rw [f,h.self_of_nhds,mul_div_mul_left _ _ t]
  have u : V37CycleClockLoad.clock (bodyHistory c19SliceKernel s 0) i = rad s i / 19 :=
    (g.2 0).2.1 i
  unfold relativeDent bodyDent
  rw [u,sub_sub_cancel]
  simp [rad,radius]

/-- The observation length, aperture and beam may all vary with resolution.
This is a clock calibration, with no signal-speed or radar assumption. -/
theorem windowResponse (p : ℕ → Shot) (a : ℕ → ℝ) (i : ℕ → CubicSite) (m : ℕ → ℕ)
    (ha : ∀ j, 0 < a j) (mesh : Tendsto a atTop (𝓝 0))
    {d : ℝ} (hd : 0 < d)
    (sep : Tendsto (fun j => a j*latticeRadius (i j)) atTop (𝓝 d))
    (pre : ∀ᶠ j in atTop, 0 < m j ∧ depth (p j).j + 2*(m j:ℤ) ≤ depth (i j)) :
    Tendsto (fun j => deriv (fun s => durationAt (p j) (i j) (s/a j) (m j) /
      durationAt (p j) (i j) 0 (m j)) 0) atTop (𝓝 (-(mu/d))) := by
  apply (LightDeflection.Standard.pointScales 0 a i ha mesh hd sep).1.congr'
  filter_upwards [pre] with j h
  have u : Tendsto (fun s : ℝ => s/a j) (𝓝 0) (𝓝 0) := by
    simpa using! ((hasDerivAt_id' (0:ℝ)).div_const (a j)).continuousAt.tendsto
  symm
  apply Filter.EventuallyEq.deriv_eq
  exact u.eventually (clockRatio (p j) (i j) h.1 h.2)

/-- Matched source-on and source-off intervals, potentially with different
endpoints. Keep the change of the endpoint, base rate and pulse separately. -/
theorem matchedDuration (p : Shot) (i : CubicSite) (m : ℕ)
    (quiet : depth p.j + 2*(m:ℤ) ≤ depth i) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ N M : ℕ, m ≤ N → m ≤ M →
    durationAt p i s N - durationAt p i 0 M =
      Wave.tick * ((N:ℝ) - M) * (χref/19) -
      Wave.tick * N * (s * c19SliceKernel i / 19) +
      (clockChange p i s m N - clockChange p i 0 m M) := by
  have h := clockSplit p i m quiet
  filter_upwards [h] with s hs
  intro N M hn hm
  rw [hs N hn,h.self_of_nhds M hm]
  unfold rad radius
  ring

end LightDeflection.Receiver
