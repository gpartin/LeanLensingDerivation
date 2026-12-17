import LightDeflection.Matched
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

open Stage2

/-- Work on the straight last link of the alternative route, minus
work on the slanted last link of the route through the tip. -/
def imbalance (j : CubicSite) (d : C19Neighbor) (s : ℝ) :=
  response2 (endSite j d) (nb j d) (lead j) s - via j d s
def imbalanceRate (j : CubicSite) (d : C19Neighbor) :=
  2 * alternate * (c19SliceKernel (nb j d) - c19SliceKernel (lead j))

theorem swappedRate (i m h : CubicSite) :
    workRate i h m - workRate i m h =
    2 * alternate * (c19SliceKernel h - c19SliceKernel m) := by
  unfold workRate P1 R1 alternate
  ring

theorem imbalanceDerivative {j : CubicSite} (hj : 2 ≤ lateral j)
    {d : C19Neighbor} (hd : rise d = 1) :
    HasDerivAt (imbalance j d) (imbalanceRate j d) 0 := by
  have k : -1 ≤ skew d := (show ∀ t, rise t = 1 → -1 ≤ skew t by decide) d hd
  have n (i : CubicSite) (h : 0 < lateral i) : i ≠ 0 := by
    rintro rfl
    exact (lt_irrefl (0:ℤ)) h
  have a := n (endSite j d) (by rw [endSite,lateralStep,leadSide]; omega)
  have b := n (lead j) (by rw [leadSide]; omega)
  have c := n (nb j d) (by rw [lateralStep]; omega)
  have t := (workDerivative _ _ _ a c b).sub (viaDerivative hj hd)
  rw [viaRate,swappedRate] at t
  exact t

private theorem strictRight {f g : ℝ → ℝ} {a b : ℝ}
    (df : HasDerivAt f a 0) (dg : HasDerivAt g b 0) (hf : f 0 = 0) (hg : g 0 = 0)
    (lt : a < b) : ∀ᶠ s : ℝ in 𝓝[>] 0, f s < g s := by
  have t := dg.sub df
  filter_upwards [t.tendsto_slope_zero_right.eventually (lt_mem_nhds (sub_pos.mpr lt)),
    self_mem_nhdsWithin] with s h hs
  change 0 < s at hs
  simp only [Pi.sub_apply,zero_add,hg,hf,sub_zero,smul_eq_mul] at h
  exact sub_pos.mp (pos_of_mul_pos_right h (inv_nonneg.mpr hs.le))

set_option maxHeartbeats 900000 in
theorem imbalanceOrder {j : CubicSite} (hj : 2 ≤ lateral j)
    {d : C19Neighbor} (hd : rise d = 1) (ho : skew d = 1) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, imbalance j d s < imbalance j (flipDir d) s := by
  have lt : imbalanceRate j d < imbalanceRate j (flipDir d) := by
    unfold imbalanceRate
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right (pairOrder j _ rfl (by omega) ho) _)
      (mul_pos (by norm_num) coefficientSigns.2.1)
  have z (v) : imbalance j v 0 = 0 := by rw [imbalance,workBase,viaBase,sub_self]
  exact strictRight (imbalanceDerivative hj hd)
    (imbalanceDerivative hj ((flipFacts d).1.trans hd)) (z d) (z _) lt

def straightWork (q : History) (j : CubicSite) (d : C19Neighbor) :=
  current q 1 0 (endSite j d) 14

theorem routeGap {q : History} {j : CubicSite} {s : ℝ} {u : ℂ}
    (t : Starting q j s u) (hb : Bath (history s)) {d : C19Neighbor} (hd : rise d = 1) :
    straightWork q j d - exitWork q j d = factor (c19Weight d) (gain*u)*imbalance j d s := by
  rw [straightWork,otherExact t hb hd,exitExact t hb hd,imbalance,mul_sub]

private theorem diffNeg {x y z : ℝ} (p : 0 < z) (h : x < y) :
    1*(z*x) + -1*(z*y) < 0 := by linarith only [mul_lt_mul_of_pos_left h p]

set_option maxHeartbeats 900000 in
theorem gapSign {q : History} {j : CubicSite} {s : ℝ} {u : ℂ}
    (t : Starting q j s u) (hb : Bath (history s)) (lit : gain*u ≠ 0)
    (order : ∀ d ∈ outerThree, imbalance j d s < imbalance j (flipDir d) s) :
    (∑ d ∈ six, (skew d:ℝ)*(straightWork q j d - exitWork q j d)) < 0 := by
  rw [pairSix]
  apply Finset.sum_neg
  · intro d hd
    obtain ⟨r,k⟩ := outerFacts hd
    rw [routeGap t hb r,routeGap t hb ((flipFacts d).1.trans r),(flipFacts d).2.1,k,keepWeight]
    push_cast
    have w : 0 < c19Weight d := by unfold c19Weight; split <;> norm_num
    have f : 0 < factor (c19Weight d) (gain*u) := by
      unfold factor
      have pos := Complex.normSq_pos.mpr lit
      positivity
    exact diffNeg f (order d hd)
  · exact ⟨2,by decide⟩

end LightDeflection.Dynamic
