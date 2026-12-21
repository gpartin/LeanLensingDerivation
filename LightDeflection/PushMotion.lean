import LightDeflection.PushSlope
import LightDeflection.PushDose
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

/-- One signed coordinate unit from i to j. -/
def path (i j : CubicSite) (u : Shape) (a p s : ℝ) :=
  center u {i,j} (launchPair {i,j} (driveAt j p) a s) (history s)

def speedAfter (i j : CubicSite) (u : Shape) (a p s : ℝ) :=
  (path i j u a p s 2 - path i j u a p s 1) / (1/19)

def acceleration (i j : CubicSite) (u : Shape) (a p s : ℝ) :=
  accel (path i j u a p s) 0

variable {i j : CubicSite} {u : Shape}

theorem chargePair (e : Link i j) (x : Shape) (a : ℝ) :
    ∀ᶠ s : ℝ in 𝓝 0, amount {i,j} (launchPair {i,j} x a s) (history s) =
      (dose i s + dose j s)/(1/19) := by
  filter_upwards [matterStart {i,j} x a i,matterStart {i,j} x a j] with s p q
  rw [amount,moment,Finset.sum_pair e.ne,p,q]
  simp [add_mul]

theorem positiveDose {i : CubicSite} (hi : i ≠ 0) :
    ∀ᶠ s : ℝ in 𝓝 0, 0 < dose i s := by
  apply (loadContinuous i hi).2.continuousAt.eventually
  apply lt_mem_nhds
  rw [dose,popZero,pitchZero]
  exact mul_pos background_interior.1 positiveS

theorem dynamics (e : Link i j) (hi : i ≠ 0) (hj : j ≠ 0)
    (hu : u j-u i = 1) (a p : ℝ) :
    ∀ᶠ s : ℝ in 𝓝 0,
      path i j u a p s 1 = path i j u a p s 0 ∧
      speedAfter i j u a p s = linkAccel i j a p s / 19 ∧
      acceleration i j u a p s = linkAccel i j a p s := by
  filter_upwards [environment,chargePair e (driveAt j p) a,onLink e hi hj a p] with s h c l
  obtain ⟨z,y⟩ := shortCenter (pairDressed {i,j} (driveAt j p) a h.1)
    e rfl (noOuter _ _ _ h.1) u
  rw [c,l,hu] at y
  change path i j u a p s 1 = path i j u a p s 0 at z
  change path i j u a p s 2 - path i j u a p s 1 = _ at y
  refine ⟨z,?_,?_⟩
  · rw [speedAfter,y,linkAccel]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  · rw [acceleration,accel,show ∀ a b c : ℝ, a-2*b+c=(a-b)-(b-c) by intros; ring,
      y,z,sub_self,sub_zero,H,linkAccel]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring

theorem freeSpeed (e : Link i j) (hi : i ≠ 0) (hj : j ≠ 0)
    (hu : u j-u i = 1) (a p : ℝ) :
    speedAfter i j u a p 0 = mobility a * p := by
  rw [(dynamics e hi hj hu a p).self_of_nhds.2.1,linkBase]

theorem sourceSlope (e : Link i j) (hi : i ≠ 0) (hj : j ≠ 0)
    (hu : u j-u i = 1) (a : ℝ) :
    HasDerivAt (acceleration i j u a 0) (fallScale a*(dclock j-dclock i)) 0 := by
  apply (linkResponse i j hi hj a).congr_of_eventuallyEq
  filter_upwards [dynamics e hi hj hu a 0] with s h
  exact h.2.2

theorem sourceFreePush (e : Link i j) (hi : i ≠ 0) (hj : j ≠ 0)
    (hu : u j-u i = 1) (a : ℝ) :
    HasDerivAt (fun p => speedAfter i j u a p 0) (mobility a) 0 := by
  simp only [freeSpeed e hi hj hu]
  simpa using! (hasDerivAt_id' (0:ℝ)).const_mul (mobility a)

theorem startingRest (e : Link i j) (hi : i ≠ 0) (hj : j ≠ 0)
    (hu : u j-u i = 1) (a : ℝ) :
    acceleration i j u a 0 0 = 0 := by
  rw [(dynamics e hi hj hu a 0).self_of_nhds.2.2]
  simpa [div_eq_zero_iff] using linkBase i j a 0

end LightDeflection.Matter
