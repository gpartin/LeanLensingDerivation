import LightDeflection.PacketBound
import LightDeflection.NetBound
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

def correction (a : Launch) (e : ℝ) (j : CubicSite) (s : ℝ) :=
  responseTotal (along a e j s) (along a e j 0) j
def penalty (a : Launch) (e : ℝ) (j : CubicSite) (s : ℝ) :=
  errorTotal (along a e j s) (along a e j 0) j

theorem finiteQuadratic (a : Launch) (e : ℝ) (j : CubicSite) (N : ℕ) :
    QuadraticAt (fun s => penalty a e j s N) := by
  exact quadraticSum (Finset.range N)
    (fun n s => errorAt (along a e j s) (along a e j 0) (screen j) sideways (n+2))
    (fun n => detectorQuadratic (q:=along a e j) (packetSmooth a e (tandem j) (depth j))
      (screen j) sideways (n+2))

theorem firstRate (a : Launch) (e : ℝ) {j : CubicSite} (hj : 2 ≤ lateral j) :
    Tendsto (fun s => -earlyTurn (along a e j s) j / s) (𝓝[>] 0) (𝓝 (margin a j)) := by
  have t := (slopeRight (sideDerivative a e (tandemTip j) hj)).neg
  simp only [(originReadings a e (tandemTip j)).1,sub_zero,smul_eq_mul] at t
  apply t.congr
  intro s
  rw [monitor,transverseOnly,earlyTurn,along,runHead,neg_div,div_eq_inv_mul]

private theorem smallPenalty {f g : ℝ → ℝ} {m : ℝ}
    (a : Tendsto (fun s => f s / s) (𝓝[>] 0) (𝓝 0))
    (b : Tendsto (fun s => -g s / s) (𝓝[>] 0) (𝓝 m)) (p : 0 < m) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, f s < -g s / 2 := by
  filter_upwards [a.eventually_lt (b.div_const 2) (half_pos p),
    self_mem_nhdsWithin] with s hs hp
  change f s / s < -g s / s / 2 at hs
  rw [div_right_comm] at hs
  exact (div_lt_div_iff_of_pos_right (show 0 < s from hp)).mp hs

private theorem mustMove {w g r f : ℝ} (p : f < -g / 2) (k : |w-g-r| ≤ f) :
    f < -g / 2 ∧ (0 ≤ w → -g / 2 < r) :=
  ⟨p,fun hw => by linarith only [p,(abs_le.mp k).2,hw]⟩

/-- At any fixed cutoff the simultaneous changes alone cannot erase the
inward margin. The size of the source neighborhood may depend on N. -/
theorem cannotReverseAlone (a : Launch) (e : ℝ) {j : CubicSite}
    (hj : 2 ≤ lateral j) (N : ℕ) :
    ∀ᶠ s : ℝ in 𝓝[>] 0,
      penalty a e j s N < -earlyTurn (along a e j s) j / 2 ∧
      (0 ≤ window (along a e j s) (screen j) (N+2) 0 sideways →
        (-earlyTurn (along a e j s) j)/2 < correction a e j s N) := by
  have h := smallPenalty (f:=fun s => penalty a e j s N)
    (g:=fun s => earlyTurn (along a e j s) j)
    (finiteQuadratic a e j N).small (firstRate a e hj) (marginPos a hj)
  exact h.mono fun s hs => mustMove hs (totalError (along a e j s) (referenceBalanced a e j) N)

end LightDeflection.Dynamic
