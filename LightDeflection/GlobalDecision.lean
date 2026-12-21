import LightDeflection.ForwardVisibility
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (j : CubicSite) (s : ℝ) (cut : ℕ → ℤ)

def insideEnergy (b : ℝ) (n : ℕ) :=
  ∑ i ∈ (downstream (cloud j n) (cut n)).filter (fun i => b * ahead j i < inwardAxis j i),
    Carrier.energy (lit (setup j) s) n i

def impulseMoment (r : Coordinate) (a : Axis) (n : ℕ) :=
  2 * (n:ℝ) * momentum j s a 0 +
  (∑ k ∈ Finset.range n, (2 * ((n:ℝ)-k) - 1) * transfer j s a k) +
  remaining j s cut r n

def excess (b : ℝ) (n : ℕ) :=
  impulseMoment j s cut (inwardAxis j) sideways n - b * impulseMoment j s cut (ahead j) alongAxis n

theorem exactExcess (b : ℝ) (n : ℕ) :
    excess j s cut b n =
      beamMoment j s cut (inwardAxis j) n - b * beamMoment j s cut (ahead j) n := by
  rw [excess,beamMoment,beamMoment,frontLaw j s _ _ _ (measureInward j),
    frontLaw j s _ _ _ (measureAhead j),weightedTransfer,weightedTransfer]
  rfl

theorem insideBound {n : ℕ} (near : depth j < cut n) {b : ℝ} (hb : 0 ≤ b) :
    excess j s cut b n ≤ 2*((n:ℝ)+1) * insideEnergy j s cut b n := by
  rw [exactExcess,beamMoment,beamMoment,frontMoment,frontMoment,insideEnergy,
    Finset.sum_filter,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have he := Carrier.positive (lit (setup j) s) n i
  have hd := lt_of_lt_of_le near (Finset.mem_filter.mp hi).2
  have hp : 0 ≤ ahead j i := sub_nonneg.mpr (by exact_mod_cast hd.le)
  have w := narrow j (N:=n+1) (Finset.mem_filter.mp hi).1
  rw [← mul_assoc,← sub_mul]
  split
  · apply mul_le_mul_of_nonneg_right _ he
    have u : |inwardAxis j i| + ahead j i ≤ 2 * ((n:ℝ)+1) := by
      rw [inwardAxis,abs_neg,arm,ahead]
      exact_mod_cast (show |lateral i - lateral j| + (depth i - depth j) ≤ 2*((n:ℤ)+1) by omega)
    linarith only [u,hp,le_abs_self (inwardAxis j i),mul_nonneg hb hp]
  next h =>
    rw [mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt h)) he

theorem signFromTransfer (bath : Bath (Stage2.history s)) {n : ℕ} (hn : 0 < n)
    (near : depth j < cut n) (far : cut n ≤ depth j + 2*(n:ℤ)) (b : ℝ) :
    b < heading j s cut n ↔ 0 < excess j s cut b n := by
  have h : 0 < beamMoment j s cut (ahead j) n := (strictlyForward j bath hn near far).2
  rw [heading,lt_div_iff₀ h,exactExcess,sub_pos]

theorem sustainedFromTransfer (bath : Bath (Stage2.history s)) {b m : ℝ}
    (hb : 0 < b) (hm : 0 < m)
    (geom : ∀ᶠ n in atTop, depth j < cut n ∧ cut n ≤ depth j + 2*(n:ℤ))
    (margin : ∀ᶠ n : ℕ in atTop, m*((n:ℝ)+1) ≤ excess j s cut b n) :
    ∀ᶠ n in atTop, b < heading j s cut n ∧ m/2 ≤ insideEnergy j s cut b n := by
  filter_upwards [eventually_gt_atTop (0:ℕ),geom,margin] with n hn h g
  have pos : 0 < (n:ℝ)+1 := by positivity
  refine ⟨(signFromTransfer j s cut bath hn h.1 h.2 b).mpr
    (lt_of_lt_of_le (mul_pos hm pos) g),?_⟩
  have e := g.trans (insideBound j s cut h.1 hb.le)
  apply le_of_mul_le_mul_right _ pos
  linarith only [e]

end LightDeflection.Dynamic.Flyby.Modes
