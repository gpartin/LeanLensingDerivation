import LightDeflection.CombinedSlope
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology


variable (j : CubicSite)
def nativeSensitivity : Field := fun n i => deriv (fun s => increment j s n i) 0

attribute [local irreducible] launchField increment

theorem tangentRecurrence (n : ℕ) (i : CubicSite) :
    let x := fun k => deriv (fun s => launchField j s k i) 0
    x (n+2) = 2 * x (n+1) - x n + nativeSensitivity j n i := by
  have e : (fun s => increment j s n i) = fun s =>
      launchField j s (n+2) i - (2*launchField j s (n+1) i - launchField j s n i) := by
    funext s; rw [nativeStep]; ring
  have d := (smoothField j (n+2) i).hasDerivAt.fun_sub
    (((smoothField j (n+1) i).hasDerivAt.const_mul 2).fun_sub (smoothField j n i).hasDerivAt)
  dsimp only [nativeSensitivity]
  rw [e,d.deriv]
  ring

theorem fieldTangent (n : ℕ) (i : CubicSite) :
    HasDerivAt (fun s => launchField j s n i) (twiceSummed (nativeSensitivity j) n i) 0 := by
  let x := fun k => deriv (fun s => launchField j s k i) 0
  have start (k : ℕ) (h : k = 0 ∨ k = 1) : x k = 0 := by
    have e : (fun s => launchField j s k i) = fun _ : ℝ => launchField j 0 k i :=
      funext fun s => congrFun (identicalStart j s k h) i
    unfold x
    rw [e,deriv_const]
  have v (k : ℕ) : x (k+1) - x k = ∑ r ∈ Finset.range k, nativeSensitivity j r i := by
    induction k with
    | zero => simp [start 0 (.inl rfl),start 1 (.inr rfl)]
    | succ k ih =>
      have st : x (k+2) = 2 * x (k+1) - x k + nativeSensitivity j k i := tangentRecurrence j k i
      rw [Finset.sum_range_succ,← ih,st]; ring
  have e : twiceSummed (nativeSensitivity j) n i = x n := by
    cases n with
    | zero => simp [twiceSummed,start 0 (.inl rfl)]
    | succ n =>
      simp only [twiceSummed,Nat.add_sub_cancel,← v]
      have t := Finset.sum_range_sub (fun k => x (k+1)) n
      simpa only [start 1 (.inr rfl),sub_zero] using t
  rw [e]
  exact (smoothField j n i).hasDerivAt

theorem squaredResponse {f : ℝ → ℂ} {v : ℂ} (h : HasDerivAt f v 0) :
    HasDerivAt (fun s => Complex.normSq (f s)) (2 * dotR (f 0) v) 0 := by
  have a : HasDerivAt (fun s => (f s).re) v.re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h
  have b : HasDerivAt (fun s => (f s).im) v.im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h
  convert (a.mul a).add (b.mul b) using 1
  · funext s; simp [Complex.normSq_apply]
  · simp [dotR,Complex.mul_re]; ring

end LightDeflection.Dynamic.Flyby.Modes
