import LightDeflection.EncounterMirror
import LightDeflection.EncounterAngle
noncomputable section
namespace LightDeflection.EmptyFar
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000

open LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes

variable (a : Launch) (e : ℝ) (A : Patch) {b : ℤ} {s : ℝ}

theorem lateralZero (sym : reflected b A = A) (ok : b = 0 ∨ s = 0) (t : ℤ) (n : ℕ) :
    layerFlow A (finiteWave a e A s) t inAxis n = 0 := by
  let q := finiteWave a e A s
  have u (m i) : Carrier.amp q m i = Carrier.amp q m (mirror b i) :=
    congrFun (congrFun (congrArg (fun x : Q => x.chi) (mirrorPulse a e A sym ok m)) i) 0
  have v (i d) : Carrier.flow q n i d = Carrier.flow q n (mirror b i) (flipDir d) := by
    unfold Carrier.flow
    rw [keepWeight,← mirroredNeighbor,u n i,u (n+1) i,u (n+2) i,
      u n (nb i d),u (n+1) (nb i d),u (n+2) (nb i d)]
  let D := (reach A (n+2)).filter (fun j => depth j = t)
  let f (i) := ∑ d, inAxis d * Carrier.flow q n i d
  have w (i) : f i = -f (mirror b i) := by
    unfold f
    rw [← Finset.sum_neg_distrib]
    apply Fintype.sum_equiv flipDir
    intro d
    rw [v i d,inAxis,inAxis,Links.sideFlip]
    ring
  have eq : (∑ i ∈ D, f i) = -∑ i ∈ D, f i := by
    have r : reflected b D = D := mirrorBand A sym (n+2) t
    conv_rhs => rw [← r,reflected,Finset.sum_image (Function.Involutive.injective (twice b)).injOn,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => w i
  change (∑ i ∈ D, f i) = 0
  linarith

theorem cleanControl (sym : reflected b A = A) (t : ℤ) (N : ℕ) :
    baseSum a e A t inAxis N = 0 := by
  unfold baseSum raw
  apply Finset.sum_eq_zero
  intro n _
  rw [← actualLayer a e A t inAxis n 0 le_rfl]
  exact lateralZero a e A sym (.inr rfl) t n

theorem reducedRate (sym : reflected b A = A) (t : ℤ) (N : ℕ) :
    turnRate a e A t N = changeSum a e A t inAxis N / baseSum a e A t forward N := by
  rw [turnRate,rotationRate,cleanControl a e A sym]
  by_cases h : baseSum a e A t forward N = 0
  · simp [h]
  · simp only [zero_mul,sub_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero]
    field_simp

theorem centeredNull (sym : reflected 0 A = A) (p q : ℤ) (N : ℕ) (z : ℝ) :
    deflected a e A p q N z = 0 := by
  have u (t : ℤ) (x : ℝ) : raw A (finiteWave a e A x) t inAxis N = 0 :=
    Finset.sum_eq_zero fun n _ => lateralZero a e A sym (.inl rfl) t n
  simp [deflected,bearingAt,u]

/-- The series are taken AFTER the finite weak-source response.
Convergence is an explicit hypothesis at each fixed plane. -/
structure PassageSum (t : ℤ) where
  power : ℝ
  side : ℝ
  positive : 0 < power
  passes : HasSum (layerFlow A (run a e A 0) t forward) power
  responds : HasSum (delta a e A t inAxis) side

variable {p q : ℤ}

theorem accumulated (sym : reflected b A = A) (x : PassageSum a e A p) :
    Tendsto (turnRate a e A p) atTop (𝓝 (x.side/x.power)) := by
  simp_rw [show turnRate a e A p = fun N =>
    changeSum a e A p inAxis N / baseSum a e A p forward N from
      funext (reducedRate a e A sym p)]
  exact x.responds.tendsto_sum_nat.div x.passes.tendsto_sum_nat x.positive.ne'

theorem passageLimit (sym : reflected b A = A) (x : PassageSum a e A p)
    (y : PassageSum a e A q) :
    (∀ᶠ N in atTop, HasDerivWithinAt (deflected a e A p q N)
      (turnRate a e A q N - turnRate a e A p N) (Set.Ici 0) 0) ∧
    Tendsto (fun N => turnRate a e A q N - turnRate a e A p N)
      atTop (𝓝 (y.side/y.power - x.side/x.power)) := by
  refine ⟨?_, (accumulated a e A sym y).sub (accumulated a e A sym x)⟩
  filter_upwards [x.passes.tendsto_sum_nat.eventually (Ioi_mem_nhds x.positive),
    y.passes.tendsto_sum_nat.eventually (Ioi_mem_nhds y.positive)] with N u v
  exact netSlope a e A p q N u v

theorem inwardTest (sym : reflected b A = A) (x : PassageSum a e A p)
    (y : PassageSum a e A q) :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop, c ≤ turnRate a e A q N - turnRate a e A p N) ↔
      x.side*y.power < y.side*x.power := by
  have t := (passageLimit a e A sym x y).2
  rw [← div_lt_div_iff₀ x.positive y.positive,← sub_pos]
  constructor
  · rintro ⟨c,hc,u⟩
    exact hc.trans_le (ge_of_tendsto t u)
  · intro h
    obtain ⟨c,u,v⟩ := exists_between h
    exact ⟨c,u,(t.eventually (Ioi_mem_nhds v)).mono (fun _ w => le_of_lt (Set.mem_Ioi.mp w))⟩

end LightDeflection.EmptyFar
