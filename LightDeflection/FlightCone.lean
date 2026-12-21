import LightDeflection.Flight

/-! A causal width bound for a two-site pulse. -/
noncomputable section
namespace LightDeflection.Dynamic.Flyby
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (a : Launch) (e : ℝ) (j : CubicSite)

theorem narrow {i : CubicSite} {N : ℕ} (hi : i ∈ reach (tandem j) N) :
    |lateral i - lateral j| + depth i ≤ depth j + 2*(N:ℤ) := by
  induction N generalizing i with
  | zero =>
    simp only [reach,tandem,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with h|h <;> subst i
    · simp
    · have h : lateral (back j) = lateral j := by
        rw [back,lateralStep,show skew 14 = 0 by rfl,add_zero]
      rw [retreat,h,sub_self,abs_zero]
      omega
  | succ n ih =>
    rw [reach,expand,Finset.mem_union] at hi
    rcases hi with h|h
    · have := ih h
      omega
    · obtain ⟨k,hk,l⟩ := Finset.mem_biUnion.mp h
      obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp l
      have k1 := ih hk
      have k2 : |skew d| + rise d ≤ 2 := by exact (show ∀ d, |skew d| + rise d ≤ 2 by decide) d
      rw [lateralStep,stepDepth,← rise,show lateral k + skew d - lateral j = (lateral k - lateral j) + skew d by ring]
      have := abs_add_le (lateral k - lateral j) (skew d)
      omega

def room (j : CubicSite) (N : ℕ) (t : ℤ) : ℝ :=
  ((depth j + 2*((N:ℤ)+1) - t : ℤ) : ℝ)

theorem delay {t : ℤ} {N : ℕ} (early : depth j + 2*((N:ℤ)+1) < t) (w : Bond) (s : ℝ) :
    scan (pair a e j) t w s N = 0 := by
  unfold scan plane
  apply Finset.sum_eq_zero
  intro i hi
  have h := narrow j (i:=i) (N:=N+1) hi
  have := abs_nonneg (lateral i - lateral j)
  have v : ¬ t ≤ depth i := by omega
  simp [v]

theorem width {t : ℤ} {N : ℕ} {i : CubicSite} (hi : i ∈ reach (tandem j) (N+1))
    (d : C19Neighbor) (deep : t ≤ depth i) {s : ℝ}
    (active : transfer (pair a e j) s N i d ≠ 0) :
    |offset (lateral j) i d| ≤ room j N t := by
  have h := narrow j hi
  have p : |lateral (nb i d) - lateral j| ≤ depth j + 2*((N:ℤ)+1) - t := by
    by_cases h1 : i ∈ reach (tandem j) N
    · have h2 := narrow j h1
      have u : |skew d| ≤ 2 := by exact (show ∀ d, |skew d| ≤ 2 by decide) d
      rw [lateralStep,show lateral i + skew d - lateral j = (lateral i - lateral j) + skew d by ring]
      have := abs_add_le (lateral i - lateral j) (skew d)
      omega
    · have k : nb i d ∈ reach (tandem j) N := by
        by_contra bad
        exact active (untouched (pair a e j) s N i d h1 bad)
      have v := narrow j k
      rw [stepDepth] at v
      have := (bounds d).1
      omega
  have w : |lateral i - lateral j| ≤ depth j + 2*((N:ℤ)+1) - t := by omega
  have x : |arm (lateral j) i| ≤ room j N t := by unfold arm room; exact_mod_cast w
  have y : |arm (lateral j) (nb i d)| ≤ room j N t := by unfold arm room; exact_mod_cast p
  rw [offset,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [abs_add_le (arm (lateral j) i) (arm (lateral j) (nb i d)),x,y]

/-- At the extremal permitted plane the first moment is zero for
every source strength. No claim of a nonzero signal at that plane. -/
theorem edgeZero (N : ℕ) (s : ℝ) :
    scan (pair a e j) (depth j + 2*((N:ℤ)+1)) (offset (lateral j)) s N = 0 := by
  unfold scan plane
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro d _
  split
  · next h =>
      by_cases z : transfer (pair a e j) s N i d = 0
      · rw [z,mul_zero]
      have k := width a e j hi d h.1 z
      simp [room] at k
      rw [k,zero_mul]
  · rfl

end LightDeflection.Dynamic.Flyby
