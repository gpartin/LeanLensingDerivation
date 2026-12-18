import LightDeflection.GlobalMoment
import LightDeflection.GlobalLaunch
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

theorem phaseForward : 0 < phase ∧ phase < Real.pi := by
  have e := Wave.phase_exact ray (Real.pi/3)
  change 2*(1-Real.cos phase) = dt^2 * symbol (Real.pi/3) at e
  rw [launchSymbol] at e
  have h : 0 ≤ phase ∧ phase ≤ Real.pi := by
    unfold phase Wave.phaseStep
    constructor
    · apply mul_nonneg (by norm_num)
      exact Real.arcsin_nonneg.mpr (by
        apply mul_nonneg (by norm_num [Wave.tick,ApprovedLight.step])
        exact mul_nonneg (by positivity) (Real.sqrt_nonneg _))
    · linarith [Real.arcsin_le_pi_div_two (Wave.tick / 2 * (Real.pi/3 *
          Real.sqrt (LeanDirac.c19TransportSymbol (Wave.scale (Real.pi/3) ray) / (Real.pi/3)^2)))]
  constructor
  · apply lt_of_le_of_ne h.1
    intro eq
    rw [← eq,Real.cos_zero] at e
    norm_num [dt] at e
  · apply lt_of_le_of_ne h.2
    intro eq
    rw [eq,Real.cos_pi] at e
    norm_num [dt] at e

variable (j : CubicSite) (s : ℝ)

theorem forwardStart : 0 < momentum j s alongAxis 0 := by
  let x := launchField j s 0
  let y := launchField j s 1
  let b := back j
  let f := fun i d => beamWeight alongAxis d * bracket x y i d
  have off (i) (hi : i ∉ tandem j) : x i = 0 ∧ y i = 0 :=
    Carrier.silent (setup j) s (N:=0) hi 0 le_rfl
  have w : momentum j s alongAxis 0 = ∑ i ∈ tandem j, ∑ d, f i d := by
    symm
    apply Finset.sum_subset (reachMono (tandem j) (by decide : 0 ≤ 0+1))
    intro i _ hi
    simp [f,bracket,(off i hi).1,(off i hi).2,dotR]
  have sep : j ≠ b := by
    intro he
    have h := congrArg depth he
    rw [show b = back j from rfl,retreat] at h
    omega
  have single (i l : CubicSite) (d : C19Neighbor)
      (cover : ∀ k ∈ tandem j, k = i ∨ k = l)
      (only : ∀ e, nb i e = l → e = d) :
      (∑ e, f i e) = f i d := by
    apply Finset.sum_eq_single d
    · intro e _ ne
      by_cases h : nb i e ∈ tandem j
      · have he := (cover _ h).resolve_right (fun t => ne (only _ t))
        simp [f,bracket,he,realSwap (x i) (y i)]
      · simp [f,bracket,(off _ h).1,(off _ h).2,dotR]
    · simp
  have top : (∑ d, f j d) = f j 14 := by
    apply single j b 14 (by simp [tandem,b])
    intro d h
    have g := congrArg depth h
    rw [stepDepth,show b = back j from rfl,retreat] at g
    by_contra ne
    have := (LightDeflection.Dynamic.bounds d).2.2 ne
    omega
  have bot : (∑ d, f b d) = f b 17 := by
    apply single b j 17 (by simp [tandem,b,or_comm])
    intro d h
    have g := congrArg depth h
    rw [stepDepth,show b = back j from rfl,retreat,← rise] at g
    exact (show ∀ t, rise t = 2 → t = 17 by decide) d (by omega)
  have h := (orientationTest exampleLaunch (e:=Real.pi/3) j s phaseForward.1 phaseForward.2
      (by positivity) (by linarith [Real.pi_pos])).1
  change 0 < c19Weight 14 * (dotR (x b) (y j) - dotR (x j) (y b)) / 2 at h
  rw [w,tandem,Finset.sum_insert (by simpa using sep),Finset.sum_singleton,top,bot]
  have rev : nb b 17 = j := reverseSite j 14
  simp only [f,beamWeight,alongAxis,bracket,rev,show nb j 14 = b by rfl,
    show rise 14 = -2 by rfl,show rise 17 = 2 by rfl,realSwap (y j) (x b),realSwap (y b) (x j)]
  norm_num [c19Weight] at h ⊢
  linarith

end LightDeflection.Dynamic.Flyby.Modes
