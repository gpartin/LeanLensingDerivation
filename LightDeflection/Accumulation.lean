import LightDeflection.Fading
import LightDeflection.PairLimit
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology


variable {q : History} {j : CubicSite} {s : ℝ} {u : ℂ}

theorem fieldLimit (hq : Stage1.FreelyEvolves Wave.tick q) (h : Clears q (screen j)) (x : ℝ) :
    Tendsto (changeSum q j) atTop (𝓝 x) ↔
      Tendsto (fun N => ∑ k ∈ Finset.range N, residual q j k) atTop (𝓝 (x-changeSum q j 1)) := by
  apply grouped
  have a := (tendsto_add_atTop_iff_nat 2).mpr (changeFades hq h (lateral j))
  apply a.congr
  intro n
  rw [increment,add_sub_cancel_left]
  rfl

/-- Keep boundary and bulk together. Either one may fail to converge by itself. -/
def netPair (q : History) (j : CubicSite) (k : ℕ) :=
  boundaryMoment q (lateral j) (screen j) (2*k+3) +
  boundaryMoment q (lateral j) (screen j) (2*k+4) + 2*residual q j k

def offset (q : History) (j : CubicSite) := threshold q j - after q j 1

theorem netSum (q : History) (j : CubicSite) (N : ℕ) :
    after q j (2*N+1) = after q j 1 + ∑ k ∈ Finset.range N, netPair q j k := by
  have e : edgeSum q j (2*N+1) = edgeSum q j 1 + ∑ k ∈ Finset.range N,
      (boundaryMoment q (lateral j) (screen j) (2*k+3) +
       boundaryMoment q (lateral j) (screen j) (2*k+4)) := by
    induction N with
    | zero => simp
    | succ m ih =>
      unfold edgeSum at ih ⊢
      rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih,
        Finset.sum_range_succ (n:=m)]
      ring
  rw [lateSplit,lateSplit,e,accumulated]
  simp only [netPair,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem afterSmall (hq : Stage1.FreelyEvolves Wave.tick q) (h : Clears q (screen j)) :
    Tendsto (fun n => after q j (n+1)-after q j n) atTop (𝓝 0) := by
  have p := (edgeFades h (lateral j)).add ((changeFades hq h (lateral j)).const_mul 2)
  rw [mul_zero,add_zero] at p
  apply ((tendsto_add_atTop_iff_nat 2).mpr p).congr
  intro n
  rw [lateSplit,lateSplit]
  unfold changeSum edgeSum
  rw [Finset.sum_range_succ,Finset.sum_range_succ]
  ring

theorem pairedPassage (t : Starting q j s u) (hb : Bath (Stage2.history s))
    (gone : Clears q (screen j)) (T : ℝ) :
    passed q (screen j) sideways T ↔
    Tendsto (fun N => ∑ k ∈ Finset.range N, netPair q j k) atTop (𝓝 (offset q j - T)) := by
  rw [departureIff t hb gone,pairedLimit (afterSmall t.free gone)]
  constructor
  · intro h
    have k := h.sub_const (after q j 1)
    rw [sub_right_comm,← offset] at k
    exact k.congr fun n => by rw [netSum,add_sub_cancel_left]
  · intro h
    have k := h.const_add (after q j 1)
    rw [offset,← add_sub_assoc,add_sub_cancel] at k
    exact k.congr fun n => (netSum q j n).symm

private theorem verdict (v : History) (D : Patch) (m p s : ℝ)
    (r : passed v D sideways (m-p)) (f : passed v D forward s) (pos : 0 < s) :
    passed v D sideways (m-p) ∧ ((m-p)/s < 0 ↔ m < p) ∧
    (m < p → ∀ᶠ N in atTop, 0 < window v D N 0 forward ∧ window v D N 0 sideways < 0) := by
  refine ⟨r,?_,fun h => (cleared v D (m-p) s r f pos (sub_neg.mpr h)).2.2⟩
  rw [div_lt_iff₀ pos,zero_mul,sub_neg]

theorem pairedDirection (t : Starting q j s u) (hb : Bath (Stage2.history s))
    (gone : Clears q (screen j)) {P S : ℝ}
    (p : Tendsto (fun N => ∑ k ∈ Finset.range N, netPair q j k) atTop (𝓝 P))
    (f : passed q (screen j) forward S) (pos : 0 < S) :
    let T := offset q j - P
    passed q (screen j) sideways T ∧
    (T/S < 0 ↔ offset q j < P) ∧
    (offset q j < P → ∀ᶠ N in atTop, 0 < window q (screen j) N 0 forward ∧
      window q (screen j) N 0 sideways < 0) := by
  apply verdict q (screen j) (offset q j) P S _ f pos
  rw [pairedPassage t hb gone,sub_sub_cancel]
  exact p

end LightDeflection.Dynamic
