import LightDeflection.GlobalDecision
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology


def rayWeight (j i : CubicSite) : ℝ :=
  ∑ d : C19Neighbor, if nb i d = j then c19Weight d else 0

theorem rayNonneg (j i : CubicSite) : 0 ≤ rayWeight j i := by
  apply Finset.sum_nonneg
  intro d _
  split
  · unfold c19Weight; split <;> norm_num
  · exact le_rfl

theorem rayMirror (j i : CubicSite) :
    rayWeight j (mirror (lateral j) i) = rayWeight j i := by
  symm
  apply Fintype.sum_equiv flipDir
  intro d
  have eq : mirror (lateral j) (nb i d) = j ↔ nb i d = j := by
    rw [← (show mirror (lateral j) (nb i d) = mirror (lateral j) j ↔ nb i d = j from
      (Function.Involutive.injective (twice (lateral j))).eq_iff), fixedMirror (j:=j) rfl]
  simp only [← mirroredNeighbor,keepWeight,eq]

theorem rayOff {j i : CubicSite} (h : ∀ d, nb i d ≠ j) : rayWeight j i = 0 := by
  simp [rayWeight,h]

theorem deepDark {j i : CubicSite} (h : depth j + 2 ≤ depth i)
    (hi : lateral i ≠ lateral j) : rayWeight j i = 0 := by
  apply rayOff
  intro d hd
  have u := congrArg depth hd
  rw [stepDepth] at u
  have e : d = 14 := by
    by_contra ne
    have := (LightDeflection.Dynamic.bounds d).2.2 ne
    omega
  have v := congrArg lateral hd
  rw [lateralStep,e,show skew 14 = 0 by rfl,add_zero] at v
  exact hi v

theorem compatible {j i : CubicSite} (h : depth j + 2 ≤ depth i) (hi : lateral i < lateral j)
    (d : C19Neighbor)
    (live : rayWeight j (nb i d) ≠ 0) : lateral (nb i d) ≤ lateral j := by
  by_contra! bad
  apply live
  by_cases hd : depth j + 2 ≤ depth (nb i d)
  · exact deepDark hd bad.ne'
  have e : |skew d| - rise d ≤ 2 := (show ∀ a, |skew a| - rise a ≤ 2 by decide) d
  rw [stepDepth,← rise] at hd
  have := le_abs_self (skew d)
  rw [lateralStep] at bad
  omega

variable (j : CubicSite) (s : ℝ)
def tipAmp := (beam exampleLaunch (Real.pi/3) 1).chi j 0

theorem firstLayer (i : CubicSite) (h : depth j ≤ depth i) (ne : i ≠ j) :
    launchField j s 2 i = (rayWeight j i:ℂ) * (gain * tipAmp j) := by
  have off : i ∉ tandem j := by
    simp only [tandem,Finset.mem_insert,Finset.mem_singleton]
    rintro (e|e)
    · exact ne e
    · rw [e,retreat] at h; omega
  have z := Carrier.silent (setup j) s (N:=0) off 0 le_rfl
  have prev : launchField j s 0 i = 0 := z.1
  have now : launchField j s 1 i = 0 := z.2
  have t := initial exampleLaunch (Real.pi/3) (tandemTip j) s
  have amp (d : C19Neighbor) : launchField j s 1 (nb i d) = if nb i d = j then tipAmp j else 0 := by
    by_cases hd : depth j - 1 ≤ depth (nb i d)
    · exact t.spot _ hd
    have nd : nb i d ≠ j := by intro e; rw [e] at hd; omega
    have gap : nb i d ≠ back j := by
      intro e
      have u := congrArg depth e
      rw [stepDepth,retreat] at u
      have en : d = 14 := by
        by_contra n
        have := (LightDeflection.Dynamic.bounds d).2.2 n
        omega
      apply ne
      simpa only [en,back,reverseSite] using congrArg (fun x => nb x (c19Reverse 14)) e
    rw [ite_eq_right nd]
    exact (Carrier.silent (setup j) s (N:=0) (i:=nb i d)
      (by simp [reach,setup,pair,tandem,gap,nd]) 0 le_rfl).2
  rw [nativeStep j s i 0,prev,now]
  have eq : increment j s 0 i = (Wave.tick:ℂ)^2 *
      (0 + 2*bonds i (launchField j s 1)) := by
    rw [← firstForceZero j s i]
    rfl
  rw [eq,bonds,now]
  simp only [amp,rayWeight,Complex.ofReal_sum,Finset.sum_mul,gain,sub_zero,mul_zero,zero_add,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  split <;> push_cast <;> ring

end LightDeflection.Dynamic.Flyby.Modes
