import LightDeflection.OutwardRate
import LightDeflection.ClockSigns

/-! The axial background and the transverse difference are distinct.
Normalize the first transverse signal by its nonzero complex launch factor. -/
noncomputable section
namespace LightDeflection.Dynamic.Screen
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology Stage2

variable (a : Launch) (e : ℝ) (j : CubicSite) (d : C19Neighbor)

def profile (s : ℝ) :=
  overlap (endSite j d) (lead j) s + overlap (endSite j d) (nb j d) s

def profileRate := (2 * P1 (endSite j d) + P1 (lead j) + P1 (nb j d)) / 2

theorem profileDerivative (hj : 2 ≤ lateral j) (hd : rise d = 1) :
    HasDerivAt (profile j d) (profileRate j d) 0 := by
  have k : -1 ≤ skew d := by
    have h : ∀ t, rise t = 1 → -1 ≤ skew t := by decide
    exact h d hd
  have ne (i : CubicSite) (h : 0 < lateral i) : i ≠ 0 := by
    rintro rfl
    exact (lt_irrefl (0:ℤ)) h
  have x : endSite j d ≠ 0 := ne _ (by rw [endSite,lateralStep,leadSide]; omega)
  have y : lead j ≠ 0 := ne _ (by rw [leadSide]; omega)
  have z : nb j d ≠ 0 := ne _ (by rw [lateralStep]; omega)
  have h := (overlapRate _ _ x y).add (overlapRate _ _ x z)
  unfold profileRate
  convert h using 1
  · rfl
  · ring

theorem profileOrder (hj : 2 ≤ lateral j) (ho : skew d = 1) :
    profileRate j d < profileRate j (flipDir d) := by
  have p : 0 < 2*χref*Stage2.slope := by norm_num [Stage2.slope]
  have r := mul_lt_mul_of_pos_left (pairOrder j _ rfl (by omega) ho) p
  have t := mul_lt_mul_of_pos_left (pairOrder (lead j) _ (leadSide j) (by omega) ho) p
  unfold profileRate P1 endSite
  linarith only [r,t]

def phaseFactor :=
  gain * ((c19Weight d:ℂ) * headAmp a e j)

theorem factorLit : phaseFactor a e j d ≠ 0 := by
  have w : (c19Weight d:ℂ) ≠ 0 := by
    have h : 0 < c19Weight d := by unfold c19Weight; split <;> norm_num
    exact_mod_cast h.ne'
  exact mul_ne_zero gainNe (mul_ne_zero w (litHead a e j))

def firstChi (s : ℝ) := (along a e j s 3).chi (endSite j d) 0

def fieldRead (s : ℝ) :=
  (firstChi a e j d s / phaseFactor a e j d).re

private theorem normKick (w g A p u v : ℂ) (h : g * (w * A) ≠ 0) :
    ((g*(w*(A*yc p u)+w*A*yc p v))/(g*(w*A))).re =
      2 + (dotR p u + dotR p v)/361 := by
  rw [show g*(w*(A*yc p u)+w*A*yc p v) = g*(w*A)*(yc p u+yc p v) by ring,
    mul_div_cancel_left₀ _ h]
  simp [yc,dotR,Complex.mul_re,Complex.mul_im,div_eq_mul_inv]
  ring

theorem readLaw {s : ℝ} (hb : Bath (history s)) (hd : rise d = 1) :
    fieldRead a e j d s = 2 + profile j d s / 361 := by
  have t := initial a e (tandemTip j) s
  have v := (twoKicks t hb hd).1
  have quiet := toAxial (t.now (endSite j d) (by rw [endDepth j hd]; omega)) (hb.axis 1 _)
  unfold dc at v
  rw [quiet.1,sub_zero] at v
  unfold fieldRead firstChi along runHead
  rw [v]
  exact normKick _ _ _ _ _ _ (factorLit a e j d)

theorem firstSplit (hj : 2 ≤ lateral j) (hd : d ∈ outerThree) :
    ∀ᶠ s : ℝ in 𝓝[>] 0,
      fieldRead a e j d s < fieldRead a e j (flipDir d) s := by
  obtain ⟨h,o⟩ := outerFacts hd
  have k := (flipFacts d).1.trans h
  have zero (v : C19Neighbor) : profile j v 0 = bath + bath := by
    rw [profile,overlapZero,overlapZero]
  have pos : 0 < bath + bath := by norm_num [bath,K,w,Stage2.slope]
  have lt := compareRight (profileDerivative j d hj h) (profileDerivative j _ hj k)
    (zero _) (zero _) pos (profileOrder j d hj o)
  filter_upwards [lt,environment.filter_mono nhdsWithin_le_nhds] with s hs env
  rw [readLaw a e j _ env.1 h, readLaw a e j _ env.1 k]
  exact add_lt_add_right (div_lt_div_of_pos_right hs.2 (by norm_num : (0:ℝ)<361)) _


/-- The two sites are a true mirror pair with the same phase reference. -/
theorem mirroredSites :
    mirror (lateral j) (endSite j d) = endSite j (flipDir d) ∧
    phaseFactor a e j (flipDir d) = phaseFactor a e j d := by
  rw [endSite,mirroredNeighbor,fixedMirror (leadSide j),phaseFactor,phaseFactor,keepWeight]
  exact ⟨rfl,rfl⟩

/-- For the unspliced point background the axial magnitude difference
does not decay at all. This does not assert it for a released packet. -/
theorem axialGap (hj : 2 ≤ lateral j) (hd : d ∈ outerThree) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ n,
      let i := endSite j d
      let m := endSite j (flipDir d)
      0 < ‖(history s n).chi i 2‖ - ‖(history s n).chi m 2‖ ∧
      ‖(history s n).chi i 2‖ - ‖(history s n).chi m 2‖ =
        s * (c19SliceKernel m - c19SliceKernel i) := by
  have g := pairOrder (lead j) _ (leadSide j) (by omega) (outerFacts hd).2
  filter_upwards [environment.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s h hs n
  intro i m
  rw [(h.2 n i).1,(h.2 n m).1]
  have eq : rad s i - rad s m = s * (c19SliceKernel m - c19SliceKernel i) := by
    unfold rad radius
    ring
  exact ⟨eq.symm ▸ mul_pos (show 0 < s from hs) (sub_pos.mpr g), eq⟩

/-- Zero transverse fields at the screen on input layer 1 and layer 2. -/
theorem beforeSignal {s : ℝ} (hb : Bath (history s)) (hd : rise d = 1) :
    axial (along a e j s 1) (endSite j d) ∧ axial (along a e j s 2) (endSite j d) := by
  have t := initial a e (tandemTip j) s
  exact ⟨toAxial (t.now _ (by rw [endDepth j hd]; omega)) (hb.axis _ _),
    toAxial (endpointQuiet t hb hd) (hb.axis _ _)⟩

private theorem readDistinct {x y v w : ℂ} (h : (x / v).re < (y / w).re) (hw : w = v) :
    x ≠ y := by
  rintro rfl
  rw [hw] at h
  exact lt_irrefl _ h

private theorem distinguish (x y : ℝ → ℂ) (v w : ℂ)
    (h : ∀ᶠ s : ℝ in 𝓝[>] 0, (x s / v).re < (y s / w).re) (hw : w = v) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, x s ≠ y s :=
  h.mono fun _ hs => readDistinct hs hw

theorem chiSplit (hj : 2 ≤ lateral j) (hd : d ∈ outerThree) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, firstChi a e j d s ≠ firstChi a e j (flipDir d) s :=
  distinguish (firstChi a e j d) (firstChi a e j (flipDir d)) (phaseFactor a e j d)
    (phaseFactor a e j (flipDir d)) (firstSplit a e j d hj hd) (mirroredSites a e j d).2

end LightDeflection.Dynamic.Screen
