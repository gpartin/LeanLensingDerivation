import LightDeflection.CloudTrial
import LightDeflection.CloudSmooth
import LightDeflection.BodyCalibration
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

attribute [local fun_prop] jointCast jointStar jointRe jointIm

variable (j : CubicSite) (f g : Shape)

theorem backgroundJoint (n : ℕ) : jointRows (fun x => history x.2 n) := by
  obtain ⟨a,b⟩ := orbitLocal n
  constructor
  · intro i k; exact (a i k).comp (0 : Params) (f:=fun x => x.2) (by fun_prop)
  · intro i k; exact (b i k).comp (0 : Params) (f:=fun x => x.2) (by fun_prop)

theorem thirdJoint {a b : Params → ℂ} {p : Params → ℝ}
    (ha : ContDiffAt ℝ 1 a 0) (hb : ContDiffAt ℝ 1 b 0) (hp : ContDiffAt ℝ 1 p 0)
    (nz : p 0 ≠ 0) :
    ContDiffAt ℝ 1 (fun x : Params => a x -
        Complex.I * ↑(((1/19:ℝ)-x.1^2)/p x) * b x) 0 := by
  fun_prop (disch := exact nz)

attribute [local irreducible] LeanEinstein.Stage2.history LightDeflection.Dynamic.pop in
set_option maxHeartbeats 450000 in
theorem trialJoint (n : ℕ) : jointRows (fun x => trial j f g x.1 x.2 n) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    have a := (backgroundJoint 0).1
    have b := (backgroundJoint 0).2
    have c := (backgroundJoint 1).2
    have d : ContDiffAt ℝ 1 (fun x : Params => pop x.2 j) 0 := by
      unfold pop population radius w
      fun_prop (disch := norm_num)
    have nz : pop 0 j ≠ 0 := by
      simpa [pop,population,radius,K] using background_interior.1.ne'
    change jointRows (fun x => splitSeed j f x.1 x.2)
    constructor
    · intro i k
      fin_cases k <;> simp [splitSeed,dent] <;> fun_prop
    · intro i k
      by_cases hi : i = j
      · subst i
        have last := thirdJoint (p:=fun x : Params => pop x.2 j)
          (a:=fun x => (history x.2 0).psi j 2) (b:=fun x => (history x.2 1).psi j 2)
          (b j 2) (c j 2) d nz
        fin_cases k
        · simp [splitSeed]; fun_prop
        · simp [splitSeed]; exact contDiffAt_const
        · simpa [splitSeed] using last
      · simpa [splitSeed,hi] using b i k
  | one =>
    have a := (backgroundJoint 1).1
    have b := (backgroundJoint 1).2
    change jointRows (fun x => splitNow j g x.1 x.2)
    constructor
    · intro i k
      fin_cases k <;> simp [splitNow,dent] <;> fun_prop
    · intro i k
      by_cases hi : i = j
      · subst i
        fin_cases k <;> simp [splitNow] <;> fun_prop
      · simpa [splitNow,hi] using b i k
  | more n a b =>
    exact nextJoint (x:=fun x => trial j f g x.1 x.2 n)
      (y:=fun x => trial j f g x.1 x.2 (n+1)) a b

theorem referenceJoint (n : ℕ) : jointRows (fun x => reference x.2 f g n) := by
  have first (m : ℕ) (u : Shape) : jointRows (fun x => dent (history x.2 m) u) := by
    obtain ⟨a,b⟩ := backgroundJoint m
    constructor
    · intro i k
      fin_cases k <;> simp [dent] <;> fun_prop
    · exact b
  induction n using Nat.twoStepInduction with
  | zero => exact first 0 f
  | one => exact first 1 g
  | more n a b =>
    exact nextJoint (x:=fun x => reference x.2 f g n)
      (y:=fun x => reference x.2 f g (n+1)) a b

theorem chargeJoint (n : ℕ) (i : CubicSite) :
    ContDiffAt ℝ 1 (fun x : Params => trialExcess j f g x.1 x.2 n i) 0 := by
  have a := (trialJoint j f g n).2
  have b := (trialJoint j f g (n+1)).2
  have d := (referenceJoint f g n).2
  have e := (referenceJoint f g (n+1)).2
  simp only [trialExcess,excess,charge,LeanGauge.Matter.charge,LeanGauge.Matter.cross,asState,
    Complex.mul_im,Complex.star_def,Complex.conj_im,Complex.conj_re]
  fun_prop

end LightDeflection.Matter
