import LightDeflection.ClockWindow
import LightDeflection.Variation
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Stage2 Filter Topology
open scoped LeanEinstein.Stage2
open LightDeflection.Dynamic LightDeflection.EntranceTiming

def level (p : Shot) (i : CubicSite) (s : ℝ) (k : ℕ) :=
  size (packet p.a p.e p.F (depth p.j) s (k+1)) i

def crossing (x : ℝ → ℕ → ℝ) (b s : ℝ) : ℕ := by
  classical
  exact if h : ∃ n, b ≤ x s n then Nat.find h else 0

theorem stableIndex {x : ℝ → ℕ → ℝ} {b : ℝ} {N : ℕ}
    (cont : ∀ k, ContinuousAt (fun s => x s k) 0)
    (prior : ∀ k < N, x 0 k < b) (above : b < x 0 N) :
    ∀ᶠ s in 𝓝 (0:ℝ), crossing x b s = N := by
  classical
  have pre (n : ℕ) (h : n ≤ N) : ∀ᶠ s in 𝓝 (0:ℝ), ∀ k < n, x s k < b := by
    induction n with
    | zero => simp
    | succ n ih =>
      filter_upwards [ih (by omega),(cont n).eventually (gt_mem_nhds (prior n h))] with s a p
      intro k hk
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with l|rfl
      · exact a k l
      · exact p
  filter_upwards [pre N le_rfl,(cont N).eventually (lt_mem_nhds above)] with s a p
  have hit : ∃ n, b ≤ x s n := ⟨N,le_of_lt p⟩
  unfold crossing
  rw [dite_eq_left hit]
  exact le_antisymm (Nat.find_min' hit (le_of_lt p))
    (le_of_not_gt fun e => (a _ e).not_ge (Nat.find_spec hit))

theorem levelContinuous (p : Shot) (i : CubicSite) (k : ℕ) :
    ContinuousAt (fun s => level p i s k) 0 := by
  have r := packetSmooth p.a p.e p.F (depth p.j) (k+1)
  exact (r.1 i 0).continuousAt.norm.add (r.2 i 0).continuousAt.norm

theorem indexSlope (p : Shot) (i : CubicSite) (a b : ℝ) {N : ℕ}
    (prior : ∀ k < N, level p i 0 k < b) (above : b < level p i 0 N) :
    HasDerivAt (fun σ : ℝ => (crossing (level p i) b (σ/a) : ℝ)) 0 0 := by
  have u : Tendsto (fun s : ℝ => s/a) (𝓝 0) (𝓝 0) := by
    simpa using! ((hasDerivAt_id' (0:ℝ)).div_const a).continuousAt.tendsto
  apply (hasDerivAt_const (0:ℝ) (N:ℝ)).congr_of_eventuallyEq
  filter_upwards [u.eventually (stableIndex (levelContinuous p i) prior above)] with σ v
  exact congrArg Nat.cast v

theorem clockRegular (p : Shot) (i : CubicSite) (N : ℕ)
    (live : ∀ k < N, density ((p.run (k+1)).chi i) ≠ 0) :
    DifferentiableAt ℝ (fun s => durationAt p i s N) 0 := by
  unfold durationAt watch
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.fun_sum
  intro k hk
  have r := packetSmooth p.a p.e p.F (depth p.j) (k+1)
  have u := densitySmooth (x:=fun s => (packet p.a p.e p.F (depth p.j) s (k+1)).chi i) (r.1 i)
  exact (u.sqrt (live k (Finset.mem_range.mp hk))).div_const 19

/-- All finite source derivatives of a strict first-crossing clock time
come from the clock over the fixed record. No event shift enters. -/
theorem eventSlope (p : Shot) (i : CubicSite) (a b : ℝ) {N : ℕ}
    (prior : ∀ k < N, level p i 0 k < b) (above : b < level p i 0 N)
    (live : ∀ k < N, density ((p.run (k+1)).chi i) ≠ 0) :
    HasDerivAt (fun σ : ℝ =>
      durationAt p i (σ/a) (crossing (level p i) b (σ/a)))
      (deriv (fun s => durationAt p i s N) 0 * (1/a)) 0 := by
  have da := (hasDerivAt_id' (0:ℝ)).div_const a
  have u : Tendsto (fun s : ℝ => s/a) (𝓝 0) (𝓝 0) := by
    simpa using! da.continuousAt.tendsto
  have dc := (clockRegular p i N live).hasDerivAt
  have dc' : HasDerivAt (fun s => durationAt p i s N)
      (deriv (fun s => durationAt p i s N) 0) ((0:ℝ)/a) := by rw [zero_div]; exact dc
  apply (dc'.comp 0 da).congr_of_eventuallyEq
  filter_upwards [u.eventually (stableIndex (levelContinuous p i) prior above)] with σ v
  simp only [v,Function.comp_apply]

/-- Refining after differentiating a strict integer crossing cannot restore
a missing timing derivative, even with mesh-dependent time units. -/
theorem countLimit (p : ℕ → Shot) (i : ℕ → CubicSite) (a b c : ℕ → ℝ) (N : ℕ → ℕ)
    (strict : ∀ᶠ j in atTop, (∀ k < N j, level (p j) (i j) 0 k < b j) ∧
      b j < level (p j) (i j) 0 (N j)) :
    Tendsto (fun j => deriv (fun σ : ℝ =>
      c j * (crossing (level (p j) (i j)) (b j) (σ/a j) : ℝ)) 0)
        atTop (𝓝 0) := by
  apply (tendsto_const_nhds (x:=(0:ℝ))).congr'
  filter_upwards [strict] with j h
  have v := (indexSlope (p j) (i j) (a j) (b j) h.1 h.2).const_mul (c j)
  rw [mul_zero] at v
  exact v.deriv.symm

end LightDeflection.Receiver
