import LightDeflection.CloudJoint
import LightDeflection.CloudLag
import LightDeflection.BodyCalibration
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

variable (j : CubicSite) (f g : Shape)

theorem pinnedLimit (n : ℕ) (i : CubicSite) :
    trialExcess j f g 0 0 n i = if i = j then 1 else 0 := by
  have h := environment.self_of_nhds
  have c := splitDressed j f g 0 h.1
  induction n with
  | zero =>
    by_cases e : i = j
    · subst i
      exact (splitDose j f g 0 h.1 (h.2 _ _).2).trans (ite_eq_left rfl).symm
    · obtain ⟨a,d⟩ := c.support i (by simpa using e)
      simp [trialExcess,excess,charge,LeanGauge.Matter.charge,asState,a.1,d.1,e]
  | succ n ih =>
    rw [← ih]
    have z (k) : flow (trial j f g 0 0 (n+1)) i k = 0 := by
      rw [flowArea,axialArea (axialTrial j f g h.1 _ i)]
      simp
    apply sub_eq_zero.mp
    simpa [trialExcess,z] using excessStep c n i

def departure (n : ℕ) (x : Params) :=
  ∑ i ∈ reach {j} n, |trialExcess j f g x.1 x.2 n i - if i = j then 1 else 0|

theorem concentrated (N : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x : Params in 𝓝 0, ∀ n ∈ Finset.range (N+1), departure j f g n x < a := by
  apply (eventually_all_finset _).mpr
  intro n _
  have d (i : CubicSite) := (chargeJoint j f g n i).continuousAt
  have c : ContinuousAt (departure j f g n) 0 := by unfold departure; fun_prop
  have z : departure j f g n 0 = 0 := by simp [departure,pinnedLimit]
  exact c.eventually (gt_mem_nhds (by rwa [z]))

theorem coreRemains (n : ℕ) (x : Params) {a : ℝ} (h : departure j f g n x < a) :
    1 - a < trialExcess j f g x.1 x.2 n j := by
  have hj : j ∈ reach {j} n := reachMono {j} (Nat.zero_le n)
    (show j ∈ reach {j} 0 by simp [reach])
  have b := Finset.single_le_sum
    (f:=fun i => |trialExcess j f g x.1 x.2 n i - if i = j then 1 else 0|)
    (fun i _ => abs_nonneg _) hj
  rw [ite_eq_left rfl] at b
  linarith [(abs_lt.mp (lt_of_le_of_lt b h)).1]

end LightDeflection.Matter
