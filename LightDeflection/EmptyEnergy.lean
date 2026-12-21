import LightDeflection.EmptyRead
noncomputable section
namespace LightDeflection.EmptyFar
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000

theorem storedSlope (i : CubicSite) :
    HasDerivAt (fun s => stored s i) (228*source i) 0 := by
  let B := ∑ d : C19Neighbor, c19Weight d/2*
    (c19SliceKernel i-c19SliceKernel (infiniteGeometry.neighbor i d))^2
  have eqn (s : ℝ) : (∑ d : C19Neighbor, c19Weight d/2*
      (R s (infiniteGeometry.neighbor i d)-R s i)^2) = s^2*B := by
    unfold B
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun d _ => by unfold R; ring)
  simp_rw [stored,eqn]
  have ds := hasDerivAt_id' (0:ℝ)
  have dr := (ds.mul_const (c19SliceKernel i)).const_sub 19
  have dy := dr.pow 2
  have dw := (((dy.sub_const (19^2)).pow 5).const_mul 3).div_const (19^8)
  have dp := dw.neg.add (((ds.const_mul 12).mul_const (source i)).div dr (by norm_num))
  have E := (((((dy.sub_const (19^2)).pow 6).div_const (4*19^8)).add (dy.mul dp)).add
    (((dp.pow 2).const_mul 3).div_const 4)).add ((dy.const_mul K).div_const 2)
  have a := (E.add ((dy.const_mul (0-K)).div_const 2)).add ((ds.pow 2).mul_const B)
  convert a using 1
  · funext s
    rfl
  · norm_num
    ring

theorem pointEnergy (n : ℕ) (i : CubicSite) :
    HasDerivWithinAt (fun s => nativeEnergy (field s n) (field s (n+1)) i)
      (if i = 0 then 228 else 0) (Set.Ici 0) 0 := by
  have e : 228*source i = if i = 0 then 228 else 0 := by unfold source; split <;> simp
  rw [← e]
  apply (storedSlope i).hasDerivWithinAt.congr_of_eventuallyEq
  · filter_upwards [smallProfile] with s h
    exact (readings s h n i).2.2.2
  · exact (readings 0 (mem_of_mem_nhdsWithin (show (0:ℝ) ∈ Set.Ici 0 by simp) smallProfile) n i).2.2.2

end LightDeflection.EmptyFar
