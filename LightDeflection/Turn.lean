import LightDeflection.Six
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (a : Launch) (e : ℝ) {A : Patch} {j : CubicSite}

def turnRatio (a : Launch) (e : ℝ) (A : Patch) (j : CubicSite) (s : ℝ) :=
  monitor a e A j sideways s / monitor a e A j forward s
def tiltRate (j : CubicSite) := lateralRate j / (36*ambientWork)

theorem forwardLit (h : isolated A j) : 0 < monitor a e A j forward 0 := by
  rw [(originReadings a e h).2]
  exact mul_pos (unitPos a) (mul_pos (by norm_num) coefficientSigns.2.2)

private theorem ratioSlope {T S : ℝ → ℝ} {w x z : ℝ}
    (t : HasDerivAt T (w*x) 0) (f : DifferentiableAt ℝ S 0)
    (ht : T 0 = 0) (hs : S 0 = w*z) (hw : 0 < w) (hz : 0 < z) :
    HasDerivAt (fun s => T s / S s) (x/z) 0 := by
  have p : 0 < S 0 := hs.symm ▸ mul_pos hw hz
  convert t.div f.hasDerivAt p.ne' using 1
  rw [ht,hs,zero_mul,sub_zero]
  field_simp

theorem forwardSmooth :
    DifferentiableAt ℝ (monitor a e A j forward) 0 :=
  contrastSmooth a e A (depth j) (screen j) 2 0 forward

theorem turnDerivative (h : isolated A j) (hj : 2 ≤ lateral j) :
    HasDerivAt (turnRatio a e A j) (tiltRate j) 0 :=
  ratioSlope (sideDerivative a e h hj) (forwardSmooth a e)
    (originReadings a e h).1 (originReadings a e h).2 (unitPos a)
    (mul_pos (by norm_num) coefficientSigns.2.2)

private theorem negativeRight {f : ℝ → ℝ} {x : ℝ} (d : HasDerivAt f x 0)
    (z : f 0 = 0) (neg : x < 0) : ∀ᶠ s : ℝ in 𝓝[>] 0, f s < 0 := by
  filter_upwards [d.tendsto_slope_zero_right.eventually (gt_mem_nhds neg),self_mem_nhdsWithin]
    with s h hp
  change 0 < s at hp
  simp only [smul_eq_mul,zero_add,z,sub_zero] at h
  by_contra! hn
  exact (not_lt.mpr (mul_nonneg (inv_nonneg.mpr hp.le) hn)) h

private theorem directed {S T : ℝ → ℝ} {r : ℝ}
    (f : DifferentiableAt ℝ S 0) (p : 0 < S 0) (t : HasDerivAt T r 0)
    (z : T 0 = 0) (n : r < 0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < S s ∧ T s < 0 ∧ T s / S s < 0 := by
  filter_upwards [(f.continuousAt.eventually (lt_mem_nhds p)).filter_mono nhdsWithin_le_nhds,
    negativeRight t z n] with s hs ht
  exact ⟨hs,ht,div_neg_of_neg_of_pos ht hs⟩

set_option maxHeartbeats 900000 in
/-- Strict sign at positive weak strengths, without fitting the mode fractions. -/
theorem inward (h : isolated A j) (hj : 2 ≤ lateral j) :
    tiltRate j < 0 ∧ HasDerivAt (turnRatio a e A j) (tiltRate j) 0 ∧
    ∀ᶠ s : ℝ in 𝓝[>] 0,
      0 < monitor a e A j forward s ∧ monitor a e A j sideways s < 0 ∧
      monitor a e A j sideways s / monitor a e A j forward s < 0 := by
  have m : 0 < 36 * ambientWork := mul_pos (by norm_num) coefficientSigns.2.2
  have z : tiltRate j < 0 := div_neg_of_neg_of_pos (inwardRate hj) m
  exact ⟨z,
    turnDerivative a e h hj, directed (S:=monitor a e A j forward) (T:=monitor a e A j sideways) (forwardSmooth a e) (forwardLit a e h)
      (sideDerivative a e h hj) (originReadings a e h).1
      (mul_neg_of_pos_of_neg (unitPos a) (inwardRate hj))⟩

private theorem twoSigns {a b w p q : ℝ} (h : a = w*p) (k : b = w*q)
    (hw : 0 < w) (hp : 0 < p ∧ p < q) : 0 < a ∧ a < b := by
  rw [h,k]
  exact ⟨mul_pos hw hp.1,mul_lt_mul_of_pos_left hp.2 hw⟩

set_option maxHeartbeats 900000 in
private theorem compareLinks {q : History} {s : ℝ} {v : ℂ} {d : C19Neighbor}
    (t : Starting q j s v) (hb : Bath (Stage2.history s)) (r : rise d = 1)
    (p : 0 < factor (c19Weight d) (gain*v))
    (hv : 0 < via j d s ∧ via j d s < via j (flipDir d) s) :
    0 < exitWork q j d ∧ exitWork q j d < exitWork q j (flipDir d) := by
  have b := exitExact (d:=flipDir d) t hb ((flipFacts d).1.trans r)
  rw [keepWeight] at b
  exact twoSigns (exitExact (d:=d) t hb r) b p hv

theorem allPairs (h : isolated A j) (hj : 2 ≤ lateral j) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ d ∈ outerThree,
      let q := runHead a e A j s
      0 < exitWork q j d ∧ exitWork q j d < exitWork q j (flipDir d) := by
  rw [Filter.eventually_all_finset]
  intro d hd
  obtain ⟨r,k⟩ := outerFacts hd
  filter_upwards [environment.filter_mono nhdsWithin_le_nhds,viaOrder hj r k] with s hs hv
  have t := initial a e h s
  have p : 0 < factor (c19Weight d) (gain*(beam a e 1).chi j 0) := by
    change 0 < factor _ (headAmp a e j)
    rw [strength]
    have w : 0 < c19Weight d := by unfold c19Weight; split <;> norm_num
    exact mul_pos (unitPos a) (by positivity)
  exact compareLinks t hs.1 r p hv

/-- Control for the interpretation of this short window. At fixed head
and amplitude these readings are identical even for zero phase step. -/
theorem staticControl (h : isolated A j) :
    ∀ᶠ s : ℝ in 𝓝 0, monitor a e A j sideways s = monitor a 0 A j sideways s ∧
      monitor a e A j forward s = monitor a 0 A j forward s := by
  filter_upwards [environment] with s hs
  constructor <;> rw [monitorSum,monitorSum] <;> apply Finset.sum_congr rfl <;> intro d hd
  · have r := (Finset.mem_filter.mp hd).2
    rw [(sensor a e h hs.1 r).1,(sensor a 0 h hs.1 r).1,strength,strength]
  · have r := (Finset.mem_filter.mp hd).2
    rw [(sensor a e h hs.1 r).2,(sensor a 0 h hs.1 r).2,strength,strength]

end LightDeflection.Dynamic
