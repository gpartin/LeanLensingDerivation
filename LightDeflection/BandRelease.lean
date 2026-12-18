import LightDeflection.BandWindow
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (j : CubicSite) (s : ℝ) (N : ℕ) (C : ℝ)

/-- The signed condition includes returns and the work done by the
populated background. No pointwise monotonicity is required. -/
def releaseBound :=
  ∀ m, (∑ k ∈ Finset.range m, (2*(k:ℝ)+1)*release j s (N+k)) ≤ C

def exposure (n : ℕ) := band j s n + band j s (n+1)

theorem exposed (m : ℕ) :
    (∑ k ∈ Finset.range m, (2*(k:ℝ)+1)*release j s (N+k)) =
      (∑ k ∈ Finset.range m, exposure j s (N+k)) - 2*m*band j s (N+m) := by
  simp only [← balanceBand,exposure,Nat.add_assoc]
  exact Links.weightedSum (fun k => band j s (N+k)) m

/-- Once the band clears, a bound on signed weighted release is
equivalent to the same cap on cumulative exposure. -/
theorem releaseIff (fade : Tendsto (band j s) atTop (𝓝 0)) :
    releaseBound j s N C ↔ ∀ m, (∑ k ∈ Finset.range m, exposure j s (N+k)) ≤ C := by
  have u : Tendsto (fun k => band j s (N+k)) atTop (𝓝 0) := by
    simpa only [Nat.add_comm N] using (tendsto_add_atTop_iff_nat N).mpr fade
  constructor
  · intro h m
    have p := Links.capDirect (fun k => band j s (N+k)) C u
    have e := p (fun l => by simpa only [← balanceBand,Nat.add_assoc] using h l) m
    simpa only [Links.accumulated,exposure,Nat.add_assoc] using e
  · intro h m
    rw [exposed]
    exact (sub_le_self _ (mul_nonneg (by positivity) (bandNonneg _ _ _))).trans (h m)

def variationCap (x : ℕ → ℝ) (N : ℕ) (B : ℝ) :=
  ∀ m, (∑ k ∈ Finset.range m, |x (N+k+1)-x (N+k)|) ≤ B

theorem rawCap (fade : Tendsto (band j s) atTop (𝓝 0)) (h : releaseBound j s N C)
    {t : ℤ} (ht : t = 2 ∨ t = 4) {w : Bond} (hw : channelWeight j w) :
    variationCap (meter raw j s t w) N C := by
  intro m
  exact (Finset.sum_le_sum (fun k _ => rawChange j s (N+k) ht hw)).trans
    ((releaseIff j s N C fade).mp h m)

theorem laterExposure (fade : Tendsto (band j s) atTop (𝓝 0)) (h : releaseBound j s N C)
    (d m : ℕ) : (∑ k ∈ Finset.range m, exposure j s (N+k+d)) ≤ C := by
  have a := (releaseIff j s N C fade).mp h (d+m)
  rw [Finset.sum_range_add] at a
  have b : 0 ≤ ∑ k ∈ Finset.range d, exposure j s (N+k) :=
    Finset.sum_nonneg fun k _ => add_nonneg (bandNonneg _ _ _) (bandNonneg _ _ _)
  simp only [Nat.add_assoc,Nat.add_comm d] at a ⊢
  exact (le_add_of_nonneg_left b).trans a

theorem windowCap (L : Window) (fade : Tendsto (band j s) atTop (𝓝 0)) (h : releaseBound j s N C)
    {t : ℤ} (ht : t = 2 ∨ t = 4) {w : Bond} (hw : channelWeight j w) :
    variationCap (meter L j s t w) N (mix L C C C C) := by
  intro m
  have a := laterExposure j s N C fade h
  apply le_trans _ (mixMono L (a 0 m) (a 1 m) (a 2 m) (a 3 m))
  simp only [mix, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  refine (filteredChange L j s (N+k) ht hw).trans_eq ?_
  simp only [bandMix,mix,exposure,Nat.add_zero]
  ring

theorem safeTail {x : ℕ → ℝ} {n : ℕ} {b : ℝ} (h : variationCap x n b) :
    ∃ l, Tendsto x atTop (𝓝 l) ∧ |l-x n| ≤ b ∧ ∀ m, |x (n+m)-x n| ≤ b := by
  let y := fun k => x (n+k+1) - x (n+k)
  have sm : Summable y := Summable.of_norm (summable_of_sum_range_le
    (fun k => norm_nonneg (y k)) (by simpa only [Real.norm_eq_abs] using
      (show ∀ m, (∑ k ∈ Finset.range m, |y k|) ≤ b from h)))
  have eq (m : ℕ) : ∑ k ∈ Finset.range m, y k = x (n+m)-x n := by
    simpa only [y,Nat.add_assoc,Nat.add_zero] using Finset.sum_range_sub (fun k => x (n+k)) m
  have bound (m) : |x (n+m) - x n| ≤ b := by
    rw [← eq]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (h m)
  have lim := sm.hasSum.tendsto_sum_nat.congr eq
  refine ⟨(∑' k, y k)+x n,?_,?_,bound⟩
  · apply (tendsto_add_atTop_iff_nat n).mp
    simpa only [sub_add_cancel,Nat.add_comm n] using lim.add_const (x n)
  · rw [add_sub_cancel_right]
    exact le_of_tendsto lim.abs (Eventually.of_forall bound)

end LightDeflection.Dynamic.Flyby.Modes
