import LightDeflection.BeamImpulse
import LightDeflection.ForceCurrent
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

def historyWork (e g : Field) (N : ℕ) : Bond := fun i d =>
  c19Weight d * ∑ n ∈ Finset.range N, pairedForce e g i (nb i d) n

def endChange (e o : Field) (N : ℕ) : Bond := fun i d =>
  c19Weight d * (endTerm e o i (nb i d) N - endTerm e o i (nb i d) 0)

theorem bondReduction {o g : Field} (h : follows o g) (e : Field) (N : ℕ)
    (i : CubicSite) (d : C19Neighbor) :
    accumulated (e+o) N i d - accumulated e N i d - accumulated o N i d =
      historyWork e g N i d + endChange e o N i d := by
  rw [historyWork,endChange,← mul_add,← forceAtLink h]
  simp only [accumulated,← Finset.sum_sub_distrib,Finset.mul_sum,crossSample,sample,mul_sub]

theorem planeReduction {o g : Field} (h : follows o g) (e : Field) (D : Patch)
    (b : ℤ) (N : ℕ) (t : ℤ) :
    mixed D b N t e o = plane D t (offset b) (historyWork e g N) +
      plane D t (offset b) (endChange e o N) := by
  simp only [mixed,moment,plane,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro d _
  split
  · rw [← mul_sub,← mul_sub,← mul_add,bondReduction h]
  · ring

variable (L : Window) (j : CubicSite) (s : ℝ) (N : ℕ) (t : ℤ)
def shared := evenPart (lateral j) (L.read (launchField j s))

def forcePlane := plane (cover j N) t (offset (lateral j))
  (historyWork (shared L j s) (L.read (gapForce j s)) N)
def remainderPlane := plane (cover j N) t (offset (lateral j))
  (endChange (shared L j s) (L.read (gapField j s)) N)

/-- Finite aperture includes the last window samples. The two pieces
are measured on the same aperture, including both time boundaries. -/
theorem forceMoment :
    contrast L j N t s = forcePlane L j s N t + remainderPlane L j s N t := by
  have h : follows (L.read (gapField j s)) (L.read (gapForce j s)) :=
    fun n i => filteredLaw j s L i n
  unfold contrast
  rw [← oddHistory]
  exact planeReduction h (shared L j s) _ _ _ _

/-- Identity window reproduces the native, unfiltered transverse reading. -/
theorem unfiltered (w : Bond) :
    collected raw j N t w s = Carrier.net (setup j) s N t w := by
  rw [collected,rawRead,launchField,nativeReadout,Carrier.net]
  symm
  unfold plane
  have sub : reach (setup j).A (N+1) ⊆ cover j N :=
    Finset.Subset.trans (reachMono (tandem j) (show N+1 ≤ N+5 by omega)) Finset.subset_union_left
  apply Finset.sum_subset sub
  intro i _ hi
  have z (d) : Carrier.across (setup j) s N i d = 0 :=
    Finset.sum_eq_zero fun n hn => Carrier.offFlow (setup j) s hi (Finset.mem_range.mp hn) d
  simp [z]

theorem nativeMoment :
    Carrier.net (setup j) s N t (offset (lateral j)) =
      forcePlane raw j s N t + remainderPlane raw j s N t := by
  rw [← unfiltered,← fromForces,forceMoment]

end LightDeflection.Dynamic.Flyby.Modes
