import LightDeflection.CloudJoint
import LightDeflection.CloudSlope
import LightDeflection.CloudLag
import LightDeflection.BodyCalibration
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

variable (j : CubicSite) (f g u : Shape)

/-- Observables on the exact nonlinear history at fixed native time. -/
def position (x : Params) (n : ℕ) :=
  center u {j} (trial j f g x.1 x.2) (reference x.2 f g) n

def responseAt (n : ℕ) (x : Params) := accel (position j f g u x) n

theorem positionJoint (n : ℕ) :
    ContDiffAt ℝ 1 (fun x => position j f g u x n) 0 := by
  have d (m : ℕ) (i : CubicSite) := chargeJoint j f g m i
  have a := environment.self_of_nhds
  have z : amount {j} (trial j f g 0 0) (reference 0 f g) ≠ 0 := by
    rw [splitAmount j f g 0 a.1 (a.2 _ _).2]
    norm_num
  unfold position center
  apply ContDiffAt.div
  · change ContDiffAt ℝ 1 (fun x : Params =>
      ∑ i ∈ reach {j} n, u i * trialExcess j f g x.1 x.2 n i) 0
    fun_prop
  · change ContDiffAt ℝ 1 (fun x : Params =>
      ∑ i ∈ ({j} : Patch), 1 * trialExcess j f g x.1 x.2 0 i) 0
    fun_prop
  · exact z

theorem responseJoint (n : ℕ) : ContDiffAt ℝ 1 (responseAt j f g u n) 0 := by
  have a := positionJoint j f g u
  unfold responseAt accel
  fun_prop

theorem flatResponse (n : ℕ) :
    ∀ᶠ s : ℝ in 𝓝 0, responseAt j f g u n (0,s) = 0 := by
  filter_upwards [environment] with s h
  have z (k : ℕ) (D : Patch) : drift D u (trial j f g 0 s k) = 0 := by
    have no (i l) : flow (trial j f g 0 s k) i l = 0 := by
      rw [flowArea,axialArea (axialTrial j f g h.1 k i)]
      simp
    simp [drift,no]
  have a := splitAmount j f g 0 h.1 (h.2 _ _).2
  change accel (center u {j} (trial j f g 0 s) (reference s f g)) n = 0
  rw [bodyAcceleration (splitDressed j f g 0 h.1) (a.trans_ne one_ne_zero)
    (n:=n) (Finset.Subset.refl _) u,z,z,sub_self,zero_div]

theorem weakAcceleration (N : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ n ∈ Finset.range (N+1),
      ∃ d : ℝ, HasDerivAt (fun s => responseAt j f g u n (t,s)) d 0 ∧ |d| < a := by
  apply (eventually_all_finset _).mpr
  intro n _
  exact smallSlope (responseJoint j f g u n) (flatResponse j f g u n) ha

end LightDeflection.Matter
