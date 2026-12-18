import LightDeflection.LinkSquares
import LightDeflection.DirectLimit
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Two depths anchored at each downstream endpoint. A C19 link
can cross at most two depth levels. -/
def lever (j : CubicSite) (i : CubicSite) := 1 + |arm (lateral j) i|
def bandWeight (j : CubicSite) (i : CubicSite) :=
  if 2 ≤ depth i ∧ depth i < 6 then lever j i else 0

theorem leverBound (j i : CubicSite) (d : C19Neighbor) :
    |offset (lateral j) i d| ≤ lever j i := by
  have v : |skew d| ≤ 2 := (show ∀ d, |skew d| ≤ 2 by decide) d
  have u : |(skew d:ℝ)| ≤ 2 := by exact_mod_cast v
  simp only [offset,lever,arm,lateralStep,Int.cast_add]
  have h := abs_le.mp (le_refl |(lateral i:ℝ) - lateral j|)
  rw [abs_le]
  constructor <;> linarith only [h.1,h.2,(abs_le.mp u).1,(abs_le.mp u).2]

theorem bandPositive (j i : CubicSite) : 0 ≤ bandWeight j i := by
  unfold bandWeight lever
  split <;> positivity

def channelWeight (j : CubicSite) (w : Bond) := w = mass ∨ w = offset (lateral j)

theorem coversLink {j : CubicSite} {t : ℤ} (ht : t = 2 ∨ t = 4)
    {w : Bond} (hw : channelWeight j w) (i : CubicSite) (d : C19Neighbor)
    (h : t ≤ depth i ∧ depth (nb i d) < t) : |w i d| ≤ bandWeight j i := by
  have a := LightDeflection.Dynamic.bounds d
  rw [stepDepth] at h
  rw [bandWeight,ite_eq_left (by omega)]
  rcases hw with rfl|rfl
  · simp [mass,lever]
  · exact leverBound _ _ _

variable (j : CubicSite) (s : ℝ)

def band (n : ℕ) := ∑ i ∈ reach (tandem j) (n+1),
  bandWeight j i * Carrier.energy (lit (setup j) s) n i

theorem bandNonneg (n : ℕ) : 0 ≤ band j s n :=
  Finset.sum_nonneg fun i _ => mul_nonneg (bandPositive j i) (Carrier.positive _ _ _)

theorem bandOn (n : ℕ) (D : Patch) (h : reach (tandem j) (n+1) ⊆ D) :
    band j s n = ∑ i ∈ D, bandWeight j i * Carrier.energy (lit (setup j) s) n i := by
  apply Finset.sum_subset h
  intro i _ hi
  rw [Carrier.offEnergy (setup j) s (N:=n) hi,mul_zero]

/-- The finite aperture includes all active sites. Outside the expanding causal region
the omitted terms are zero. -/
theorem bandCaps (n : ℕ) {t : ℤ} (ht : t = 2 ∨ t = 4) {w : Bond}
    (hw : channelWeight j w) (m : ℕ) (hm : m ≤ n+4) :
    layer j n t (fun i d => |w i d|) (linkAt (launchField j s) m) ≤ band j s m := by
  have c : reach (tandem j) (m+1) ⊆ cover j (n+1) :=
    Finset.Subset.trans (reachMono (tandem j) (show m+1 ≤ n+1+5 by omega))
      Finset.subset_union_left
  rw [bandOn j s m _ c,layer,plane]
  apply Finset.sum_le_sum
  intro i _
  rw [Carrier.energy,mul_add,Finset.mul_sum]
  refine le_add_of_nonneg_of_le (mul_nonneg (bandPositive j i)
    (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))) ?_
  apply Finset.sum_le_sum
  intro d _
  have z : 0 ≤ c19Weight d := by unfold c19Weight; split <;> norm_num
  split
  · rename_i h
    exact mul_le_mul_of_nonneg_right (coversLink ht hw i d h)
      (mul_nonneg z (linkPositive ..))
  · exact mul_nonneg (bandPositive j i) (mul_nonneg z (linkPositive ..))

/-- Exact drop, with lateral weighting and energy exchanged with the medium. -/
def release (n : ℕ) :=
  let q := lit (setup j) s
  ∑ i ∈ reach (tandem j) (n+2), bandWeight j i *
    (-(∑ d, Carrier.flow q n i d) - Carrier.exchange q n i)

theorem balanceBand (n : ℕ) : band j s n - band j s (n+1) = release j s n := by
  have c := reachMono (tandem j) (show n+1 ≤ n+2 by omega)
  rw [bandOn j s n _ c,band,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h : Stage1.FreelyEvolves Wave.tick (lit (setup j) s) := launched _ _ _ _ _
  rw [← mul_sub, ← neg_sub,Carrier.balance h]
  ring

end LightDeflection.Dynamic.Flyby.Modes
