import LightDeflection.MirrorKicks
import LightDeflection.NoLimit

/-! Calibrate the onset and test two inferences about the late response. -/
noncomputable section
namespace LightDeflection.Dynamic.Screen
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (a : Launch) (e : ℝ) (j : CubicSite) (d : C19Neighbor)

theorem readRate (hj : 2 ≤ lateral j) (hd : rise d = 1) :
    HasDerivAt (fieldRead a e j d) (profileRate j d / 361) 0 := by
  have h := ((profileDerivative j d hj hd).div_const 361).const_add 2
  apply h.congr_of_eventuallyEq
  filter_upwards [environment] with s hs
  exact readLaw a e j d hs.1 hd

/-- First-order strength response at fixed time, distinct from a time decay. -/
theorem splitRate (hj : 2 ≤ lateral j) (hd : d ∈ outerThree) :
    let c := (profileRate j (flipDir d) - profileRate j d) / 361
    0 < c ∧ Tendsto (fun s => (fieldRead a e j (flipDir d) s - fieldRead a e j d s) / s)
      (𝓝[>] 0) (𝓝 c) := by
  obtain ⟨r,o⟩ := outerFacts hd
  have k := (flipFacts d).1.trans r
  have zero (v) (hv : rise v = 1) : fieldRead a e j v 0 = 2 + (Stage2.bath + Stage2.bath) / 361 := by
    rw [readLaw a e j v environment.self_of_nhds.1 hv,profile,overlapZero,overlapZero]
  have h := slopeRight ((readRate a e j _ hj k).sub (readRate a e j d hj r))
  refine ⟨div_pos (sub_pos.mpr (profileOrder j d hj o)) (by norm_num),?_⟩
  simpa only [Pi.sub_apply,zero d r,zero _ k,sub_self,sub_zero,smul_eq_mul,← div_eq_inv_mul,
    sub_div] using h

/-- The point background is really present at the screen before arrival. -/
theorem beforeAxial (hj : 2 ≤ lateral j) (hd : d ∈ outerThree) :
    ∀ᶠ s : ℝ in 𝓝[>] 0,
      ‖(along a e j s 2).chi (endSite j (flipDir d)) 2‖ <
      ‖(along a e j s 2).chi (endSite j d) 2‖ := by
  filter_upwards [axialGap j d hj hd,environment.filter_mono nhdsWithin_le_nhds] with s g hs
  have q (v) (r : rise v = 1) : (along a e j s 2).chi (endSite j v) =
      (Stage2.history s 2).chi (endSite j v) :=
    (endpointQuiet (initial a e (tandemTip j) s) hs.1 r).2
  have r := (outerFacts hd).1
  rw [q d r,q _ ((flipFacts d).1.trans r)]
  exact sub_pos.mp (g 2).1

/-- The free equations admit bounded transverse gaps with no lateral work.
This oscillator is outside the V1 launch family. -/
theorem freeControl (hd : d ∈ outerThree) :
    ∃ (q : History) (b : ℝ), Stage1.FreelyEvolves Wave.tick q ∧ 0 < b ∧
      (∀ n, q (n+3) = q n) ∧
      (∀ n, b ≤ ‖splitField .psi q (endSite j d) (endSite j (flipDir d)) 0 n‖) ∧
      (∀ n i v, current q n 0 i v = 0) := by
  have ne : endSite j (flipDir d) ≠ endSite j d := by
    intro eq
    have t := congrArg lateral eq
    rw [endSite,endSite,lateralStep,lateralStep,(flipFacts d).2.1,(outerFacts hd).2] at t
    omega
  obtain ⟨u,v,pos,neg,uv,vu,uu⟩ := amplitudes
  refine ⟨triple (endSite j d) u v,u,tripleFree _ uv vu uu,pos,?_,?_,noCurrent _ _ _⟩
  · intro n; simp [triple]
  · intro n
    have eq (t : ℝ) : (oscillator (endSite j d) t).psi (endSite j d) 0 -
        (oscillator (endSite j d) t).psi (endSite j (flipDir d)) 0 = (t:ℂ) := by
      simp [oscillator,ne]
    change u ≤ ‖(triple (endSite j d) u v (n+1)).psi (endSite j d) 0 -
        (triple (endSite j d) u v (n+1)).psi (endSite j (flipDir d)) 0‖
    unfold triple
    rw [eq,Complex.norm_real,Real.norm_eq_abs]
    split
    · exact le_trans (by linarith : u ≤ -v) (neg_le_abs _)
    · exact le_abs_self _

end LightDeflection.Dynamic.Screen
