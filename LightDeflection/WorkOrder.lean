import LightDeflection.Coherence
import LightDeflection.Routes
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

open Stage2

/-- Distinct source contributions from the receiving site and the
intermediate site on the alternative path. -/
def receiver := 4*χref*(361*Stage2.slope + bath*(Stage2.slope-1))/361^2
def alternate := χref*Stage2.slope*(361+bath+χref^2)/361^2

theorem coefficientSigns : 0 < receiver ∧ 0 < alternate ∧ 0 < ambientWork := by
  norm_num [receiver,alternate,ambientWork,Stage2.slope,bath,w]

theorem rateDifference (i l m u v : CubicSite) :
    workRate i m u - workRate l m v =
      receiver * (c19SliceKernel i - c19SliceKernel l) +
      alternate * (c19SliceKernel u - c19SliceKernel v) := by
  unfold workRate P1 R1 receiver alternate
  ring

def via (j : CubicSite) (d : C19Neighbor) :=
  response2 (endSite j d) (lead j) (nb j d)
def viaRate (j : CubicSite) (d : C19Neighbor) :=
  workRate (endSite j d) (lead j) (nb j d)

theorem leadSide (j : CubicSite) : lateral (lead j) = lateral j := by
  rw [lead,lateralStep,show skew 17 = 0 by rfl,add_zero]

theorem closerWins {j : CubicSite} (hj : 0 < lateral j)
    {d : C19Neighbor} (hd : skew d = 1) : viaRate j d < viaRate j (flipDir d) := by
  have one := pairOrder j _ rfl hj hd
  have two := pairOrder (lead j) _ (leadSide j) hj hd
  rw [← sub_pos,viaRate,viaRate,rateDifference]
  exact add_pos (mul_pos coefficientSigns.1 (sub_pos.mpr two))
    (mul_pos coefficientSigns.2.1 (sub_pos.mpr one))

theorem viaDerivative {j : CubicSite} (hj : 2 ≤ lateral j)
    {d : C19Neighbor} (hd : rise d = 1) :
    HasDerivAt (via j d) (viaRate j d) 0 := by
  have k : -1 ≤ skew d := by
    have h : ∀ t, rise t = 1 → -1 ≤ skew t := by decide
    exact h d hd
  have n (i : CubicSite) (h : 0 < lateral i) : i ≠ 0 := by
    rintro rfl
    exact (lt_irrefl (0:ℤ)) h
  apply workDerivative
  · apply n; rw [endSite,lateralStep,leadSide]; omega
  · apply n; rw [leadSide]; omega
  · apply n; rw [lateralStep]; omega

theorem viaBase (j : CubicSite) (d : C19Neighbor) : via j d 0 = ambientWork :=
  workBase _ _ _

theorem compareRight {f g : ℝ → ℝ} {x y z : ℝ} (u : HasDerivAt f x 0) (v : HasDerivAt g y 0)
    (hf : f 0 = z) (hg : g 0 = z) (hz : 0 < z) (hxy : x < y) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < f s ∧ f s < g s := by
  have h := (v.sub u).tendsto_slope_zero_right.eventually (lt_mem_nhds (sub_pos.mpr hxy))
  have b : 0 < f 0 := hz.trans_eq hf.symm
  filter_upwards [h,self_mem_nhdsWithin,
    (u.continuousAt.eventually (lt_mem_nhds b)).filter_mono nhdsWithin_le_nhds] with s hs hp hb
  change 0 < s at hp
  simp only [Pi.sub_apply,zero_add,hf,hg,sub_self,sub_zero,smul_eq_mul] at hs
  exact ⟨hb,sub_pos.mp (pos_of_mul_pos_right hs (inv_nonneg.mpr hp.le))⟩

theorem viaOrder {j : CubicSite} (hj : 2 ≤ lateral j)
    {d : C19Neighbor} (hd : rise d = 1) (ho : skew d = 1) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < via j d s ∧ via j d s < via j (flipDir d) s := by
  have u := viaDerivative hj hd
  have v := viaDerivative hj ((flipFacts d).1.trans hd)
  exact compareRight u v (viaBase _ _) (viaBase _ _) coefficientSigns.2.2
    (closerWins (j:=j) (by omega) ho)

end LightDeflection.Dynamic
