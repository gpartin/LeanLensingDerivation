import LightDeflection.Response

noncomputable section
namespace LightDeflection
open Filter Topology LeanEinstein LeanEinstein.Stage2 LeanMetric
open LeanMetric.Interval LeanMetric.Ranging
open scoped LeanEinstein.Stage2

/-- Point-source strength in the normalization of the measured clock. -/
def mu : ℝ := (12*D/χref)/(4*Real.pi*(12*D))

theorem mu_pos : 0 < mu := by
  have hp := background_interior.2.1
  unfold mu
  positivity

/-- The off-source population is fixed, not frozen at its ambient value. -/
theorem exteriorIdentity (s u : ℝ) :
    population s u 0 / 361 = exterior A ((radius s u)^2/361) := by
  unfold population exterior A w
  ring

def localIndex (s : ℝ) (i : Site) :=
  F / fast ((radius s (c19SliceKernel i))^2/361)
    (population s (c19SliceKernel i) (FlatClock.L c19SliceKernel i) / 361)

theorem sameHistory (n : ℕ) {i : Site} (hi : i ≠ 0) :
    ∀ᶠ s : ℝ in 𝓝 0, Stage1.FreelyEvolves (1/19) (history s) ∧
      localIndex s i = indexSq (relativeDent s n i) := by
  filter_upwards [point_histories] with s hs
  refine ⟨hs.1,?_⟩
  have clock : relativeDent s n i = 1 - (radius s (c19SliceKernel i)/19)/(χref/19) := by
    unfold relativeDent bodyDent
    exact congrArg (fun x : ℝ => 1-x/(χref/19)) ((hs.2 n).2.1 i)
  have lap : FlatClock.L c19SliceKernel i = 0 := by
    rw [show FlatClock.L c19SliceKernel i = _ from c19_slice_kernel_fundamental i, ite_eq_right hi]
  have e : X*(1-relativeDent s n i)^2 = (radius s (c19SliceKernel i))^2/361 := by
    rw [clock]
    unfold X
    ring
  unfold localIndex indexSq speedSq
  rw [lap,exteriorIdentity,e]

set_option maxHeartbeats 1500000 in
theorem opticalLimit (n : ℕ) (a : ℕ → ℝ) (i : ℕ → Site)
    (ha : ∀ j, 0 < a j) (mesh : Tendsto a atTop (𝓝 0))
    {d : ℝ} (hd : 0 < d)
    (sep : Tendsto (fun j => a j*latticeRadius (i j)) atTop (𝓝 d)) :
    Tendsto (fun j => deriv (fun s => localIndex (s/a j) (i j)) 0)
      atTop (𝓝 (2*eta*(mu/d))) := by
  have lim := (continuum_point n a i ha mesh hd sep).const_mul (2*eta)
  apply lim.congr'
  filter_upwards [sep.eventually (lt_mem_nhds hd)] with j hj
  have hi : i j ≠ 0 := by
    intro he
    have hz : latticeRadius 0 = 0 := by
      unfold latticeRadius
      simp
      rfl
    change 0 < a j * latticeRadius (i j) at hj
    rw [he,hz,mul_zero] at hj
    exact lt_irrefl _ hj
  have dc := (measured_point_response n).2.1 (i j)
  have r0 : relativeDent 0 n (i j) = 0 := by
    have e := (point_histories.self_of_nhds.2 n).2.1 (i j)
    unfold relativeDent bodyDent
    rw [show V37CycleClockLoad.clock (bodyHistory c19SliceKernel 0 n) (i j) = _ from e]
    norm_num [radius]
  have da := (hasDerivAt_id' (0:ℝ)).div_const (a j)
  have dc' : HasDerivAt (fun t => relativeDent t n (i j)) (c19SliceKernel (i j)/χref)
      ((0:ℝ)/a j) := by rw [zero_div]; exact dc
  have hc := dc'.comp (0:ℝ) da
  have di : HasDerivAt indexSq (2*eta) (relativeDent (0/a j) n (i j)) := by
    rw [zero_div,r0]; exact response
  have raw := di.comp 0 hc
  simp only [Function.comp_def] at hc raw
  rw [hc.deriv]
  symm
  apply HasDerivAt.deriv
  apply raw.congr_of_eventuallyEq
  have ht : Tendsto (fun s : ℝ => s/a j) (𝓝 0) (𝓝 0) := by
    simpa using! da.continuousAt.tendsto
  filter_upwards [ht.eventually (sameHistory n hi)] with s hs
  exact hs.2
end LightDeflection
