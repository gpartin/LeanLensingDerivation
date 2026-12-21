import LightDeflection.PulseStation
noncomputable section
namespace LightDeflection.Receiver
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic hiding ratio
open LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes hiding A B
open LightDeflection.PulseSpeed
open LightDeflection.MaxwellReuse
open LightDeflection.PulseComparison
set_option maxHeartbeats 1200000
open LightDeflection.EntranceTiming

open LeanEinstein.Stage2
open scoped LeanEinstein.Stage2

/-- Uniform fractional detection by the specified clock deadline.
A schedule may vary pitch, amplitude, location and aperture. -/
def reaches (p : ℕ → Shot) (deadline : ℕ → ℝ) (value : Shot → ℕ → ℕ → ℝ) :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m in atTop, ∃ N : ℕ, m ≤ N ∧
    (p m).time m N ≤ deadline m ∧ δ*(p m).scale ≤ value (p m) m N

theorem tiny {δ : ℝ} (h : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, 2*(1/20:ℝ)^m ≤ δ/10 := by
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/20) (by norm_num : (1:ℝ)/20 < 1)).const_mul (2:ℝ)
  rw [mul_zero] at t
  exact t.eventually (ge_mem_nhds (by positivity : (0:ℝ) < δ/10))

theorem thresholdTest (p : ℕ → Shot) (deadline : ℕ → ℝ) :
    reaches p deadline Shot.read ↔ reaches p deadline Shot.tailScore := by
  constructor
  · rintro ⟨δ,h,t⟩
    refine ⟨δ/4,by positivity,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℕ),tiny h,t] with m hm r w
    obtain ⟨N,hn,b,e⟩ := w
    refine ⟨N,hn,b,?_⟩
    linarith only [((p m).trail hm N).1,e,mul_le_mul_of_nonneg_right r (p m).positive.le,
      mul_pos h (p m).positive]
  · rintro ⟨δ,h,t⟩
    refine ⟨δ/5,by positivity,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℕ),tiny h,t] with m hm r w
    obtain ⟨N,hn,b,e⟩ := w
    have d : m < N := by
      refine lt_of_le_of_ne hn ?_
      intro eq
      subst N
      have u : 0 < δ*(p m).scale := mul_pos h (p m).positive
      simp [Shot.tailScore,wakeAt,later,remainder] at e
      exact u.not_ge e
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    by_cases g : δ/5*(p m).scale ≤ (p m).read m (k+1)
    · exact ⟨k+1,hn,b,g⟩
    refine ⟨k,by omega,((p m).timeMono m (Nat.le_succ _)).trans b,?_⟩
    have z := ((p m).trail hm (k+1)).2
    unfold Shot.read at z g ⊢
    linarith only [z,e,not_le.mp g,mul_le_mul_of_nonneg_right r (p m).positive.le,
      mul_pos h (p m).positive]

theorem beforeLimit (p : ℕ → Shot) (deadline : ℕ → ℝ)
    (seen : reaches p deadline Shot.read) :
    ∀ᶠ m : ℕ in atTop, Wave.tick * (m:ℝ) * (χref/19) ≤ deadline m := by
  obtain ⟨δ,h,t⟩ := seen
  filter_upwards [t] with m w
  obtain ⟨N,le,b,_⟩ := w
  have e : (p m).time m m = Wave.tick * m * (χref/19) :=
    timeBefore _ _ _ _ m _ ((p m).rangeLaw m)
  rw [← e]
  exact ((p m).timeMono m le).trans b

/-- Uniform upper bound on arrival time per unit distance. The physical
ranging and clock scales must be supplied independently. -/
def boundedTransit (p : ℕ → Shot) (length perTick : ℕ → ℝ)
    (value : Shot → ℕ → ℕ → ℝ) :=
  ∃ v : ℝ, 0 < v ∧ reaches p (fun m => length m / (v*perTick m)) value

theorem speedTest (p : ℕ → Shot) (length perTick : ℕ → ℝ) :
    boundedTransit p length perTick Shot.read ↔ boundedTransit p length perTick Shot.tailScore := by
  unfold boundedTransit
  simp_rw [thresholdTest p]

end LightDeflection.Receiver
