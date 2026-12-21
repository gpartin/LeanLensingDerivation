import LightDeflection.BandRelease
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (L : Window) (j : CubicSite) (s : ℝ) (t : ℤ)

def guarantees (N : ℕ) (B : ℝ) :=
  ∀ r : ℤ, r = 2 ∨ r = 4 → ∀ w, channelWeight j w → variationCap (meter L j s r w) N B

theorem simultaneous {N : ℕ} {C : ℝ} (fade : Tendsto (band j s) atTop (𝓝 0))
    (h : releaseBound j s N C) :
    guarantees raw j s N C ∧ ∀ W, guarantees W j s N (mix W C C C C) :=
  ⟨fun _ ht _ hw => rawCap j s N C fade h ht hw,
    fun W _ ht _ hw => windowCap j s N C W fade h ht hw⟩

def controlledReadout (N : ℕ) (B : ℝ) (f : ℕ → ℝ) (p : ℝ) :=
  Tendsto f atTop (𝓝 p) ∧ |p-f N| ≤ B ∧ ∀ k, |f (N+k)-f N| ≤ B

theorem exactReadout {N : ℕ} {B : ℝ} (a : guarantees L j s N B)
    (ht : t = 2 ∨ t = 4) :
    controlledReadout N B (meter L j s t mass) (totalPower L j s t) ∧
    controlledReadout N B (fun n => contrast L j n t s) (totalSide L j s t) := by
  have pass (f x : ℕ → ℝ) (cap : variationCap f N B)
      (sum : ∀ n, ∑ k ∈ Finset.range n, x k = f n) :
      controlledReadout N B f (∑' k, x k) := by
    obtain ⟨p,l,r,u⟩ := safeTail cap
    have sm : HasSum x p := by
      have h : Summable (fun k => x (N+k)) := by
        apply Summable.of_norm
        apply summable_of_sum_range_le (fun k => norm_nonneg (x (N+k))) (c:=B)
        intro m
        refine le_trans (le_of_eq ?_) (cap m)
        apply Finset.sum_congr rfl
        intro k _
        rw [← sum,Finset.sum_range_succ,← sum,add_sub_cancel_left,Real.norm_eq_abs]
      have hx := (summable_nat_add_iff N).mp (by simpa only [Nat.add_comm N] using h :
        Summable (fun k => x (k+N)))
      have eq := tendsto_nhds_unique (hx.hasSum.tendsto_sum_nat.congr sum) l
      exact eq ▸ hx.hasSum
    rw [sm.tsum_eq]
    exact ⟨l,r,u⟩
  constructor
  · exact pass _ _ (a t ht mass (Or.inl rfl)) (fun n => (allSteps L j s t n).1)
  · apply pass _ _ _ (fun n => (allSteps L j s t n).2)
    simp only [fromForces]
    exact a t ht _ (Or.inr rfl)

def margin (N : ℕ) (B z : ℝ) :=
  B < meter L j s 2 mass N ∧ B < meter L j s 4 mass N ∧
  B + |z| * B < contrast L j N 2 s - z*meter L j s 2 mass N ∧
  B + |z| * B < z*meter L j s 4 mass N - contrast L j N 4 s

theorem marginTest {N : ℕ} {B z : ℝ} (h : margin L j s N B z)
    {p q m r : ℝ}
    (p₁ : |p - meter L j s 2 mass N| ≤ B) (m₁ : |m - contrast L j N 2 s| ≤ B)
    (p₂ : |q - meter L j s 4 mass N| ≤ B) (m₂ : |r - contrast L j N 4 s| ≤ B) :
    0 < p ∧ 0 < q ∧ (r/q-m/p)/2 < 0 := by
  obtain ⟨a,b,c,d⟩ := h
  have u : 0 < p := by linarith only [a,(abs_le.mp p₁).1]
  have v : 0 < q := by linarith only [b,(abs_le.mp p₂).1]
  have mul (x y : ℝ) (w : |x-y| ≤ B) : |z*(x-y)| ≤ |z| * B := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left w (abs_nonneg _)
  have x : z < m/p := (lt_div_iff₀ u).mpr (by
    linarith only [c,(abs_le.mp m₁).1,(abs_le.mp (mul _ _ p₁)).2])
  have y : r/q < z := (div_lt_iff₀ v).mpr (by
    linarith only [d,(abs_le.mp m₂).2,(abs_le.mp (mul _ _ p₂)).1])
  exact ⟨u,v,div_neg_of_neg_of_pos (sub_neg.mpr (y.trans x)) (by norm_num)⟩

theorem sustainedBand {N : ℕ} {B z : ℝ} (a : guarantees L j s N B) (h : margin L j s N B z) :
    (∀ k, 0 < meter L j s 2 mass (N+k) ∧ 0 < meter L j s 4 mass (N+k) ∧
      (reading L j (N+k) 2).secant (reading L j (N+k) 4) 2 s < 0) ∧
    0 < totalPower L j s 2 ∧ 0 < totalPower L j s 4 ∧ finalDirection L j s < 0 ∧
    Tendsto (fun n => (reading L j n 2).secant (reading L j n 4) 2 s)
      atTop (𝓝 (finalDirection L j s)) := by
  obtain ⟨p,m⟩ := exactReadout L j s 2 a (Or.inl rfl)
  obtain ⟨q,r⟩ := exactReadout L j s 4 a (Or.inr rfl)
  obtain ⟨u,v,d⟩ := marginTest L j s h p.2.1 m.2.1 q.2.1 r.2.1
  exact ⟨fun k => marginTest L j s h (p.2.2 k) (m.2.2 k) (q.2.2 k) (r.2.2 k),
    u,v,d, ((r.1.div q.1 v.ne').sub (m.1.div p.1 u.ne')).div_const 2⟩

end LightDeflection.Dynamic.Flyby.Modes
