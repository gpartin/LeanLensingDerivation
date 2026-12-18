import LightDeflection.GlobalDecision
import LightDeflection.ThirdBridge
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology


open Stage2

/-- Include the point source. The off-source theorem drops this term. -/
def matterSlope (i : CubicSite) := P1 i + 12*(if i = 0 then 1 else 0)/χref

theorem allMatterRate (i : CubicSite) :
    HasDerivAt (fun s => Complex.normSq (matter2 i s)) (matterSlope i) 0 := by
  by_cases hi : i = 0
  · apply HasDerivAt.congr_of_eventuallyEq _ (normMatter i)
    have dr := (((hasDerivAt_id' (0:ℝ)).mul_const (c19SliceKernel i)).const_sub χref)
    have dw := ((((dr.pow 2).sub_const (19^2)).pow 5).const_mul 3).div_const (19^8)
    have h := (((hasDerivAt_id' (0:ℝ)).const_mul 12).mul_const (FlatClock.L c19SliceKernel i)).div dr
      (by norm_num)
    convert (dw.const_sub K).add h using 1
    · funext s; rfl
    · rw [show FlatClock.L c19SliceKernel i = _ from c19_slice_kernel_fundamental i]
      simp only [matterSlope,P1,Stage2.slope,Pi.pow_apply,zero_mul,sub_zero]
      norm_num [hi]
      ring
  · simpa [matterSlope,hi] using matterRate i hi

theorem allOverlap (i j : CubicSite) :
    HasDerivAt (overlap i j) ((matterSlope i+matterSlope j)/2) 0 := by
  let f := fun s => Complex.normSq (matter2 i s - matter2 j s)
  have dif : DifferentiableAt ℝ f 0 := by
    have h (l) : DifferentiableAt ℝ (matter2 l) 0 := (orbitSmooth 2).2 l 2
    simp only [f,Complex.normSq_apply]
    fun_prop
  have low : IsLocalMin f 0 := by
    filter_upwards with s
    simp only [f,sameMatter i j,sub_self,map_zero]
    exact Complex.normSq_nonneg _
  have z : HasDerivAt f 0 0 := by
    have hd := dif.hasDerivAt
    rw [low.hasDerivAt_eq_zero hd] at hd
    exact hd
  have h := (((allMatterRate i).add (allMatterRate j)).sub z).div_const 2
  rw [sub_zero] at h
  apply HasDerivAt.congr_of_eventuallyEq h
  filter_upwards with s
  simp [overlap,dotR,f,Complex.normSq_apply,Complex.mul_re]
  ring


theorem slopeOrder {b : ℤ} (hb : 0 < b) {i : CubicSite} (hi : lateral i < b) :
    matterSlope (mirror b i) < matterSlope i := by
  have hm : mirror b i ≠ 0 := by
    intro e
    have h : lateral (mirror b i) = 2*b-lateral i := by simp [lateral,mirror]; ring
    rw [e,show lateral 0 = 0 by rfl] at h
    omega
  have p : 0 < 2*χref*Stage2.slope := by norm_num [Stage2.slope]
  have g := mul_lt_mul_of_pos_left (greenOrder hb i hi) p
  simp only [matterSlope,P1,ite_eq_right hm,mul_zero,zero_div,add_zero]
  exact g.trans_le (le_add_of_nonneg_right (by split <;> norm_num))

end LightDeflection.Dynamic.Flyby.Modes
