import LightDeflection.PushLaunch
import LightDeflection.PushSpring
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

theorem matterGain (p x u v : ℝ) (z : ℂ) :
    (star (z + ((p:ℂ) - ↑(2*v*x) * (⟨u,v⟩:ℂ) * ↑p)) *
      ((⟨u,v⟩:ℂ)*↑p)).im - (star z * ((⟨u,v⟩:ℂ)*↑p)).im = p^2*v := by
  simp [Complex.mul_im,Complex.mul_re]
  ring

theorem cloudGain (p x : ℝ) (z c : ℂ) (hc : Complex.normSq c = 1) :
    (star (z - c^2 * ↑x) * (c*↑p)).im - (star z * (c*↑p)).im = p*c.im*x := by
  rw [Complex.normSq_apply] at hc
  simp [pow_two,Complex.mul_im,Complex.mul_re]
  linear_combination p*c.im*x * hc

variable (A : Patch) (x : Shape) (a : ℝ)

theorem matterStart (i : CubicSite) :
    ∀ᶠ s : ℝ in 𝓝 0, excess (launchPair A x a s) (history s) 0 i =
      if i ∈ A then dose i s / (1/19) else 0 := by
  filter_upwards [environment,bathMatter i 1,popPositive i] with s h e pos
  rw [pow_one] at e
  by_cases hi : i ∈ A
  · rw [ite_eq_left hi]
    have b := matterGain (Real.sqrt (pop s i)) (x i) (turn i s) (pitch i s) ((history s 0).psi i 2)
    rw [Real.sq_sqrt pos.le] at b
    unfold excess charge LeanGauge.Matter.charge
    rw [← sub_div]
    apply congrArg (fun t : ℝ => t/(1/19))
    simp [asState,launchPair,evolve,priorPair,hi,LeanGauge.Matter.cross,Fin.sum_univ_succ,
      (h.1.axis 1 i).2.2.1,(h.1.axis 1 i).2.2.2,offsetP,e,dose,tuned,mul_assoc] at b ⊢
    linear_combination b
  · simp [excess,charge,LeanGauge.Matter.charge,asState,launchPair,evolve,priorPair,hi]

theorem cloudStart (i : CubicSite) :
    ∀ᶠ s : ℝ in 𝓝 0, cloudExcess (launchPair A x a s) (history s) 0 i =
      if i ∈ A then dose i s / (1/19) else 0 := by
  filter_upwards [environment] with s h
  by_cases hi : i ∈ A
  · rw [ite_eq_left hi]
    have b := cloudGain (rad s i) (supplement i s) ((history s 0).chi i 2)
      LeanMetric.alpha (LeanMetric.norm_unit LeanMetric.reference_rotors.1)
    have r : 0 < rad s i := by rw [← (h.2 1 i).1]; linarith [(h.1.radius 1 i).1]
    have c : 0 < LeanMetric.alpha.im := LeanMetric.reference_rotors.2.2.2.1
    have m : rad s i * LeanMetric.alpha.im * supplement i s = dose i s :=
      mul_div_cancel₀ _ (mul_pos r c).ne'
    rw [m] at b
    have e := clockMatch 1 i s
    rw [axialC,pow_one] at e
    unfold cloudExcess regulatorQ
    rw [← sub_div]
    apply congrArg (fun t : ℝ => t/(1/19))
    simp [torque,launchPair,evolve,priorPair,hi,Fin.sum_univ_succ,
      (h.1.axis 1 i).1,(h.1.axis 1 i).2.1,e,pow_two] at b ⊢
    linear_combination b
  · simp [cloudExcess,regulatorQ,launchPair,evolve,priorPair,hi]

theorem together (i : CubicSite) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ n ≤ 2, cloudExcess (launchPair A x a s) (history s) n i =
      excess (launchPair A x a s) (history s) n i := by
  filter_upwards [environment,matterStart A x a i,cloudStart A x a i] with s h p c
  have b := pairDressed A x a h.1
  have z : spring (launchPair A x a s 2) i = 0 := by
    apply smoothSpring _ (LeanMetric.alpha^2) (fun l => if l ∈ A then a else 0)
      (fun l => rad s l + if l ∈ A then supplement l s else 0)
    intro l
    rw [(followPair A x a h.1 l).2]
    by_cases m : l ∈ A <;> simp [m]
  have y : spring (history s 2) i = 0 := by
    apply smoothSpring _ (LeanMetric.alpha^2) (fun _ => 0) (rad s)
    intro l
    funext k
    fin_cases k <;> simp [(h.1.axis 2 l).1,(h.1.axis 2 l).2.1,clockMatch,axialC]
  have m := separationStep b 0 i
  have w := separationStep b 1 i
  have same1 : launchPair A x a s 1 = history s 1 := rfl
  rw [same1] at m
  rw [z,y] at w
  intro n hn
  interval_cases n <;> linarith

end LightDeflection.Matter
