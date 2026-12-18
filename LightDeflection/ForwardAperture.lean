import LightDeflection.RightStream
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Aperture
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (r : Run) (t : ℤ) (w : Bond) (N : ℕ)

def slopePlus (q : ℝ → History) (n : ℕ) : Bond := fun i k =>
  gate (stream (q 0) n i k) (deriv (fun s => stream (q s) n i k) 0)

def selectedRate : Bond := fun i k =>
  ∑ n ∈ Finset.range N, (slopePlus (lit r) n i k - slopePlus (blank r) n i k)

def forwardRate := plane (reach r.A (N+1)) t w (selectedRate r N)

theorem selectedRight (i : CubicSite) (k : C19Neighbor) :
    Right (fun s => selected r plus s N i k) (selectedRate r N i k) := by
  unfold selected selectedRate
  apply rightSum
  intro n _
  exact rightSub
    (gateRight (streamSmooth (q:=lit r) (packetSmooth r.a r.e r.A r.c) n i k))
    (gateRight (streamSmooth (q:=blank r) (packetSmooth r.a r.e ∅ r.c) n i k))

theorem forwardRight :
    Right (fun s => direction r plus t w s N) (forwardRate r t w N) := by
  unfold direction forwardRate plane
  apply rightSum
  intro i _
  apply rightSum
  intro k _
  by_cases h : t ≤ depth i ∧ depth (nb i k) < t
  · simp only [h]
    exact rightScale _ (selectedRight r N i k)
  · simp only [Right,h,ite_false,sub_self,zero_div]
    exact tendsto_const_nhds

/-- No independent differentiability assumption on the return channel
is required for finite cutoffs. -/
theorem returnRight :
    Right (fun s => direction r minus t w s N)
      (forwardRate r t w N - deriv (fun s => scan r t w s N) 0) := by
  have p := rightSub (forwardRight r t w N) (fromSmooth (smoothScan r t w N))
  simpa only [grossSplit,add_sub_cancel_left] using p

theorem rightContinuous {f : ℝ → ℝ} {d : ℝ} (h : Right f d) :
    Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := by
  have m : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  unfold Right at h
  have t := (h.mul m).add_const (f 0)
  rw [mul_zero,zero_add] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [div_mul_cancel₀ _ (ne_of_gt (show 0<s from hs)),sub_add_cancel]

end LightDeflection.Dynamic.Flyby.Aperture
