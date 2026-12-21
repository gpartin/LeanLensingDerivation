import LightDeflection.EmptyRoots
import LightDeflection.EmptyBand
noncomputable section
namespace LightDeflection.EmptyFar
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 350000

open LeanMetric.Interval
def deficit (s : ℝ) (i : CubicSite) := 1 - R s i^2/361
def high (s : ℝ) (i : CubicSite) := fast (R s i^2/361) (P s i/361)
def low (s : ℝ) (i : CubicSite) := spatial (R s i^2/361) (P s i/361)

theorem deficitBounds (s : ℝ) (hs : 0 ≤ s) (h : Valid s) (i : CubicSite) :
    0 ≤ deficit s i ∧ deficit s i < 1 := by
  have t : R s i ≤ 19 := sub_le_self _ (mul_nonneg hs (kernelPositive i).le)
  unfold deficit
  constructor <;> nlinarith [(h i).1]

theorem exactRoots (s : ℝ) (hs : 0 ≤ s) (h : Valid s) (i : CubicSite) (hi : i ≠ 0) :
    high s i = upper (deficit s i) ∧ low s i = lower (deficit s i) := by
  have a := factorRoot _ (deficitBounds s hs h i).1
  rw [show 1 - deficit s i = R s i ^ 2 / 361 by unfold deficit; ring,
    show 3 * deficit s i ^ 5 = P s i/361 from (outerMatter s i hi).symm] at a
  exact a

theorem zeroValid : Valid 0 :=
  mem_of_mem_nhdsWithin (show (0:ℝ) ∈ Set.Ici 0 by simp) smallProfile

theorem deficitSlope (i : CubicSite) :
    HasDerivAt (fun s => deficit s i) (2*c19SliceKernel i/19) 0 := by
  have d := (((((hasDerivAt_id' (0:ℝ)).mul_const (c19SliceKernel i)).const_sub 19).pow 2).div_const
      361).const_sub 1
  norm_num at d
  convert d using 1 <;> first | rfl | ring

theorem rootSlope (d : ℝ → ℝ) (b : ℝ) (dd : HasDerivAt d b 0) (z : d 0 = 0)
    (f g : ℝ → ℝ) (k : ℝ) (h : HasDerivAt f k 0)
    (he : ∀ s, 0 ≤ s → Valid s → g s = f (d s)) :
    HasDerivWithinAt g (k*b) (Set.Ici 0) 0 := by
  have p : HasDerivAt f k (d 0) := by rw [z]; exact h
  have q := p.comp 0 dd
  have a : g =ᶠ[𝓝[≥] (0:ℝ)] f ∘ d := by
    filter_upwards [smallProfile,self_mem_nhdsWithin] with s h1 h2
    exact he s h2 h1
  exact q.hasDerivWithinAt.congr_of_eventuallyEq a (he 0 le_rfl zeroValid)

theorem localResponse (i : CubicSite) (hi : i ≠ 0) :
    HasDerivWithinAt (fun s => high s i) 0 (Set.Ici 0) 0 ∧
    HasDerivWithinAt (fun s => low s i) (-2*c19SliceKernel i/19) (Set.Ici 0) 0 := by
  have z : deficit 0 i = 0 := by norm_num [deficit,R]
  have p := rootSlope _ _ (deficitSlope i) z upper (fun s => high s i) 0 upperSlope
    (fun s hs h => (exactRoots s hs h i hi).1)
  have q := rootSlope _ _ (deficitSlope i) z lower (fun s => low s i) (-1) lowerSlope
    (fun s hs h => (exactRoots s hs h i hi).2)
  rw [zero_mul] at p
  rw [show -1 * (2*c19SliceKernel i/19) = -2*c19SliceKernel i/19 by ring] at q
  exact ⟨p,q⟩

end LightDeflection.EmptyFar
