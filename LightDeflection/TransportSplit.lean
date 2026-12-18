import LightDeflection.SlabSteering
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (j : CubicSite) (s : ℝ)

def inwardTransport (n : ℕ) := ∑ i ∈ slab j n, -drift j s n i
def withdrawal (z : ℝ) (n : ℕ) :=
  ∑ i ∈ slab j n, -(arm (lateral j) i - z) * Carrier.work (setup j) s n i

theorem distinguish (z : ℝ) (n : ℕ) :
    steering j s z n = withdrawal j s z n + inwardTransport j s n := by
  simp only [steering,withdrawal,inwardTransport,sub_eq_add_neg,Finset.sum_add_distrib]

theorem siteFlowBound (n : ℕ) (i : CubicSite) :
    (∑ d, |Carrier.flow (lit (setup j) s) n i d|) ≤
      Carrier.energy (lit (setup j) s) n i + Carrier.energy (lit (setup j) s) (n+1) i := by
  have e (k : ℕ) :
      (∑ d, c19Weight d * linkAt (launchField j s) k i (nb i d)) ≤
        Carrier.energy (lit (setup j) s) k i := by
    rw [Carrier.energy]
    exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))
  apply le_trans _ (add_le_add (e n) (e (n+1)))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro d _
  have p : 0 ≤ c19Weight d := by unfold c19Weight; split <;> norm_num
  rw [Carrier.flow, abs_mul,abs_of_nonneg p,← mul_add]
  exact mul_le_mul_of_nonneg_left (fluxBound ..) p

theorem driftStepBound (n : ℕ) (i : CubicSite) :
    |drift j s (n+1) i - drift j s n i| ≤
      Carrier.energy (lit (setup j) s) n i + Carrier.energy (lit (setup j) s) (n+1) i := by
  simp only [drift,← sub_div,← Finset.sum_sub_distrib,← mul_sub,Carrier.across,
    Finset.sum_range_succ,add_sub_cancel_left,Finset.sum_div]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (siteFlowBound j s n i)
  apply Finset.sum_le_sum
  intro d _
  have u : |sideways d| ≤ 2 := by
    have x : |skew d| ≤ 2 := (show ∀ d, |skew d| ≤ 2 by decide) d
    have y : |(skew d:ℝ)| ≤ 2 := by exact_mod_cast x
    have eq : sideways d = -(skew d:ℝ) := by simp [sideways,skew]
    rwa [eq,abs_neg]
  rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ (by norm_num : (0:ℝ)<2),
    mul_comm _ (2:ℝ)]
  exact mul_le_mul_of_nonneg_right u (abs_nonneg _)

theorem transportStep (n : ℕ) :
    |inwardTransport j s (n+1) - inwardTransport j s n| ≤ exposure j s n := by
  have sub := reachMono (tandem j) (show n+1 ≤ n+2 by omega)
  have e : inwardTransport j s n = ∑ i ∈ slab j (n+1), -drift j s n i := by
    have inc : slab j n ⊆ slab j (n+1) := by
      intro i hi
      obtain ⟨a,b⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨sub a,b⟩
    apply Finset.sum_subset inc
    intro i hi hn
    have a : i ∉ reach (tandem j) (n+1) :=
      fun x => hn (Finset.mem_filter.mpr ⟨x,(Finset.mem_filter.mp hi).2⟩)
    have off (d) : Carrier.across (setup j) s n i d = 0 :=
      Finset.sum_eq_zero fun k hk => Carrier.offFlow (setup j) s a (Finset.mem_range.mp hk) d
    simp [drift,off]
  rw [e,inwardTransport,← Finset.sum_sub_distrib,exposure,bandOn j s n _ sub,
    band,← Finset.sum_add_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [slab,strip,Finset.sum_filter]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_add]
  have p := add_nonneg (Carrier.positive (lit (setup j) s) n i)
    (Carrier.positive (lit (setup j) s) (n+1) i)
  split
  · rename_i h
    rw [neg_sub_neg,abs_sub_comm]
    refine (driftStepBound j s n i).trans (le_mul_of_one_le_left p ?_)
    rw [bandWeight,ite_eq_left (by omega),lever]
    simp
  · exact mul_nonneg (bandPositive _ _) p

theorem transportCap {N : ℕ} {C : ℝ} (fade : Tendsto (band j s) atTop (𝓝 0))
    (h : releaseBound j s N C) : variationCap (inwardTransport j s) N C := by
  intro m
  exact (Finset.sum_le_sum fun k _ => transportStep j s (N+k)).trans
    ((releaseIff j s N C fade).mp h m)

theorem separateLimits (hj : depth j = -2) {N : ℕ} {C : ℝ}
    (fade : Tendsto (band j s) atTop (𝓝 0)) (h : releaseBound j s N C)
    (p : 0 < totalPower raw j s 2) (q : 0 < totalPower raw j s 4) :
    ∃ D X : ℝ, controlledReadout N C (inwardTransport j s) D ∧
      Tendsto (withdrawal j s (nearCenter j s)) atTop (𝓝 X) ∧
      D + X = -(2*totalPower raw j s 4)*finalDirection raw j s ∧
      (finalDirection raw j s < 0 ↔ 0 < D + X) ∧
      (C < inwardTransport j s N → 0 < D ∧ ∀ k, 0 < inwardTransport j s (N+k)) := by
  obtain ⟨D,lim,b,r⟩ := safeTail (transportCap j s fade h)
  have a := slabLimit j s hj fade h p q
  have w := a.sub lim
  refine ⟨D,_,⟨lim,b,r⟩,w.congr ?_,?_,?_,?_⟩
  · intro n
    rw [distinguish,add_sub_cancel_right]
  · ring
  · rw [show ∀ x : ℝ, D + (x-D) = x by intro x; ring]
    exact slabSign j s hj fade h p q a
  · intro small
    refine ⟨by linarith only [(abs_le.mp b).1,small],?_⟩
    intro k
    linarith only [(abs_le.mp (r k)).1,small]

end LightDeflection.Dynamic.Flyby.Modes
