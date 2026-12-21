import LightDeflection.NativeOnset
import LightDeflection.PushMotion
import LightDeflection.BodyExtension
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

/-- Test a single inward diagonal from an outer site to j. -/
def outward (j : CubicSite) := mirror (lateral j + 1) j
def inwardChart (i : CubicSite) : ℝ := -(lateral i:ℝ)/2

theorem radialLink (j : CubicSite) : Link (outward j) j ∧
    inwardChart j - inwardChart (outward j) = 1 := by
  have z : lateral (outward j) = lateral j + 2 := by
    simp [lateral,outward,mirror]
    ring
  refine ⟨⟨?_,?_⟩,?_⟩
  · funext k
    fin_cases k <;> norm_num [outward,mirror,stepAt,c19Coord,lateral] <;> omega
  · intro h
    rw [h] at z
    omega
  · unfold inwardChart
    rw [z]
    push_cast
    ring

theorem nearer {j : CubicSite} (h : 0 < lateral j) :
    outward j ≠ 0 ∧ j ≠ 0 ∧ 0 < dclock j - dclock (outward j) := by
  have p := (radialLink j).2
  have m := greenOrder (b:=lateral j+1) (by omega) j (by omega)
  refine ⟨?_,?_,sub_pos.mpr (div_lt_div_of_pos_right m (by norm_num))⟩
  · intro e
    rw [e] at p
    unfold inwardChart at p
    rw [show lateral 0 = 0 by rfl] at p
    have z : (0:ℝ) < lateral j := by exact_mod_cast h
    push_cast at p
    linarith
  · rintro rfl
    exact (lt_irrefl (0:ℤ)) h

def restDifference (i j : CubicSite) (s : ℝ) :=
  19*(Real.arccos (turn i s) - Real.arccos (turn j s))

theorem calibrated {i j : CubicSite} (e : Link i j) (hi : i ≠ 0) (hj : j ≠ 0)
    {u : Shape} (hu : u j-u i = 1) {a : ℝ} (ha : a ≠ 0) :
    deriv (acceleration i j u a 0) 0 /
      deriv (fun p => speedAfter i j u a p 0) 0 = deriv (restDifference i j) 0 := by
  have k : HasDerivAt (restDifference i j)
      (19*H*g/S * (dclock j-dclock i)) 0 := by
    convert ((restGradient i hi).sub (restGradient j hj)).const_mul 19 using 1
    · rfl
    · ring
  rw [(sourceSlope e hi hj hu a).deriv,(sourceFreePush e hi hj hu a).deriv,k.deriv,
    div_eq_inv_mul,← mul_assoc,← normalizedResponse ha]
  rfl

theorem inwardRelease {j : CubicSite} (h : 0 < lateral j) {a : ℝ} (ha : a ≠ 0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < acceleration (outward j) j inwardChart a 0 s := by
  obtain ⟨hi,hj,order⟩ := nearer h
  obtain ⟨e,u⟩ := radialLink j
  have z : 0 < fallScale a := by
    have x : 0 < g := by norm_num [g,Stage2.slope,w]
    unfold fallScale H
    positivity
  filter_upwards [LightDeflection.Dynamic.Flyby.Modes.positiveGrowth (sourceSlope e hi hj u a)
    (startingRest e hi hj u a) (mul_pos z order),self_mem_nhdsWithin] with s b t
  exact lt_trans (mul_pos (half_pos (mul_pos z order)) (show 0 < s from t)) b.1

end LightDeflection.Matter
