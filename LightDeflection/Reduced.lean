import LightDeflection.LoadCancellation
import LightDeflection.Accumulation
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology


variable {q r : History} {j : CubicSite} {s : ℝ} {u : ℂ}

def survivingSum (q : History) (j : CubicSite) (N : ℕ) :=
  ∑ n ∈ Finset.range N, layerSum q j remaining n

theorem selfGone (h : ∀ i ∈ screen j, fadesAt q i) :
    Tendsto (selfMoment q j) atTop (𝓝 0) := by
  have a (i) (hi : i ∈ screen j) :
      Tendsto (fun n => arm (lateral j) i * selfPotential (q n) i) atTop (𝓝 0) := by
    have c := (h i hi).1.norm.pow 2
    have p := (h i hi).2.norm.pow 2
    have z := ((((p.const_mul 2).mul c).add (p.pow 2)).div_const 4).const_mul (arm (lateral j) i)
    simpa [selfPotential,pPower,cPower,Complex.normSq_eq_norm_sq] using z
  unfold selfMoment
  simpa using! tendsto_finsetSum (screen j) a

/-- Only component decay on the six sites is needed for this cancellation.
No rate and no summability hypothesis on the two loads individually. -/
theorem loadElimination (t : Starting q j s u) (hb : Bath (Stage2.history s))
    (h : ∀ i ∈ screen j, fadesAt q i) :
    Tendsto (fun N => changeSum q j N - survivingSum q j N) atTop (𝓝 0) := by
  apply ((tendsto_add_atTop_iff_nat 2).mpr (selfGone h)).congr
  intro n
  rw [telescoping,startEmpty t hb,sub_zero,survivingSum,add_sub_cancel_right]

def reduced (q : History) (j : CubicSite) (N : ℕ) :=
  edgeSum q j N + 2 * survivingSum q j N

theorem reducedFinite (t : Starting q j s u) (hb : Bath (Stage2.history s)) (N : ℕ) :
    after q j N = reduced q j N + 2*selfMoment q j (N+2) := by
  rw [lateSplit,telescoping,startEmpty t hb,reduced,survivingSum]
  ring

theorem reducedPassage (t : Starting q j s u) (hb : Bath (Stage2.history s))
    (gone : Clears q (screen j)) (T : ℝ) :
    passed q (screen j) sideways T ↔ Tendsto (reduced q j) atTop (𝓝 (threshold q j - T)) := by
  have h := selfGone (q:=q) (j:=j) (fun i hi => gone.fade i (Finset.mem_union_left _ hi))
  have z := ((tendsto_add_atTop_iff_nat 2).mpr h).const_mul 2
  rw [mul_zero] at z
  rw [departureIff t hb gone]
  constructor
  · intro p
    have a := p.sub z
    rw [sub_zero] at a
    apply a.congr
    intro n
    rw [reducedFinite t hb,add_sub_cancel_right]
  · intro p
    have a := p.add z
    rw [add_zero] at a
    exact a.congr fun n => (reducedFinite t hb n).symm

theorem netVerdict (t : Starting q j s u) (hb : Bath (Stage2.history s))
    (gone : Clears q (screen j)) {S L : ℝ} (lit : 0 < S)
    (f : passed q (screen j) forward S)
    (p : Tendsto (reduced q j) atTop (𝓝 L)) :
    let T := threshold q j - L
    passed q (screen j) sideways T ∧
    Tendsto (fun n => window q (screen j) n 0 sideways / window q (screen j) n 0 forward)
      atTop (𝓝 (T/S)) ∧ (T/S < 0 ↔ threshold q j < L) := by
  intro T
  have h : passed q (screen j) sideways T := by
    unfold T; rw [reducedPassage t hb gone,sub_sub_cancel]; exact p
  refine ⟨h,?_,?_⟩
  · unfold passed at h f
    exact h.div f lit.ne'
  · unfold T; rw [div_lt_iff₀ lit,zero_mul,sub_neg]

end LightDeflection.Dynamic
