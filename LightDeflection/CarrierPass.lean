import LightDeflection.CarrierEnergy
import LightDeflection.FlightCone
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Carrier
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

variable (r : Run) (s : ℝ)

theorem emptyAmp (n : ℕ) (i : CubicSite) : amp (blank r s) n i = 0 :=
  (dark r.a r.e r.c s n i).1

theorem emptyRecord (n : ℕ) (i : CubicSite) (d : C19Neighbor) :
    energy (blank r s) n i = 0 ∧ flow (blank r s) n i d = 0 := by
  simp [energy,linkEnergy,flow,flux,emptyAmp,dotR]

theorem silent {N : ℕ} {i : CubicSite} (hi : i ∉ reach r.A N)
    (n : ℕ) (hn : n ≤ N) :
    amp (lit r s) n i = 0 ∧ amp (lit r s) (n+1) i = 0 := by
  obtain ⟨a,b⟩ := compact r.a r.e r.A r.c s n i (fun h => hi (reachMono r.A hn h))
  exact ⟨(congrFun a.2 0).trans (emptyAmp r s n i),
    (congrFun b.2 0).trans (emptyAmp r s (n+1) i)⟩

theorem offFlow {N : ℕ} {i : CubicSite} (hi : i ∉ reach r.A (N+1))
    {n : ℕ} (hn : n < N) (d : C19Neighbor) : flow (lit r s) n i d = 0 := by
  rw [reach] at hi
  have a := silent r s (smaller hi) n hn.le
  have b := silent r s (smaller hi) (n+1) hn
  have c := silent r s (around hi d) n hn.le
  have e := silent r s (around hi d) (n+1) hn
  simp [flow,flux,a.1,a.2,b.2,c.1,c.2,e.2,dotR]

theorem offEnergy {N : ℕ} {i : CubicSite} (hi : i ∉ reach r.A (N+1)) :
    energy (lit r s) N i = 0 := by
  rw [reach] at hi
  have a := silent r s (smaller hi) N le_rfl
  have c (d) := silent r s (around hi d) N le_rfl
  simp [energy,linkEnergy,a.1,a.2,fun d => (c d).1,fun d => (c d).2]

def across (N : ℕ) : Bond := fun i d => ∑ n ∈ Finset.range N, flow (lit r s) n i d

def net (N : ℕ) (t : ℤ) (w : Bond) := plane (reach r.A (N+1)) t w (across r s N)

theorem cut (N : ℕ) (t : ℤ) {w : Bond} (hw : evenBond w) :
    net r s N t w = ∑ i ∈ downstream (reach r.A (N+1)) t, ∑ d, w i d * across r s N i d := by
  apply bondDownstream _ _ hw
  · intro i d
    simp only [across,reverse,Finset.sum_neg_distrib]
  · intro i h d
    exact Finset.sum_eq_zero fun n hn => offFlow r s h (Finset.mem_range.mp hn) d

def work (N : ℕ) (i : CubicSite) := ∑ n ∈ Finset.range N, exchange (lit r s) n i

theorem atSite (N : ℕ) (i : CubicSite) :
    energy (lit r s) N i - energy (lit r s) 0 i = work r s N i + ∑ d, across r s N i d := by
  rw [← Finset.sum_range_sub (fun n => energy (lit r s) n i) N]
  unfold across work
  rw [Finset.sum_comm (s:=Finset.univ),← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ => balance (q:=lit r s) (launched _ _ _ _ _) n i

def volume (N : ℕ) (t : ℤ) := ∑ i ∈ downstream (reach r.A (N+1)) t, energy (lit r s) N i

def supplied (N : ℕ) (t : ℤ) := ∑ i ∈ downstream (reach r.A (N+1)) t, work r s N i

theorem downstreamBalance (N : ℕ) (t : ℤ) (start : ∀ i, t ≤ depth i → i ∉ reach r.A 1) :
    volume r s N t = net r s N t mass + supplied r s N t := by
  rw [cut r s N t evenMass,volume,supplied,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have z := offEnergy r s (N:=0) (start i (Finset.mem_filter.mp hi).2)
  simpa only [z,sub_zero,mass,one_mul,add_comm] using atSite r s N i

theorem pairBalance (a : Launch) (e : ℝ) (j : CubicSite) (N : ℕ) (t : ℤ)
    (ht : depth j + 2 < t) :
    volume (pair a e j) s N t =
      net (pair a e j) s N t mass + supplied (pair a e j) s N t := by
  apply downstreamBalance
  intro i h hi
  have h1 := narrow (N:=1) j hi
  have h2 := abs_nonneg (lateral i - lateral j)
  omega

/-- The crossing moment differs from the moment of energy present downstream.
Both the exchange moment and sideways transport within the volume enter. -/
theorem momentLaw (N : ℕ) (t b : ℤ) :
    net r s N t (offset b) =
      ∑ i ∈ downstream (reach r.A (N+1)) t,
        (arm b i * (energy (lit r s) N i - energy (lit r s) 0 i - work r s N i) -
        (∑ d, sideways d * across r s N i d)/2) := by
  rw [cut r s N t (evenOffset b)]
  apply Finset.sum_congr rfl
  intro i _
  rw [atSite,add_sub_cancel_left,Finset.mul_sum,Finset.sum_div,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  rw [offset,armStep b i d]
  ring

end LightDeflection.Dynamic.Flyby.Carrier
