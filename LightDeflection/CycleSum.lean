import LightDeflection.CyclePair
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

theorem phaseQuiet (n k : ℕ) (hn : 0 < n) (z : ℤ) (h : 2*(k:ℤ)+2 < z) :
    phasePass n k z = 0 := by
  have a := mixQuiet n k hn
  simp [phasePass,skewCut,edgeSkew,a z (by omega),a (z-1) (by omega),
    a (z-2) (by omega),a (z+1) (by omega),dotR]

theorem phaseZero (n z : ℕ) (hn : 0 < n) (hz : 2 < z) :
    phaseSaved n 0 z = 0 := by
  obtain ⟨a,b⟩ := notYet n 1 0 hn (by omega) (by omega) z (by omega)
  obtain ⟨c,d⟩ := notYet n 1 1 hn (by omega) le_rfl z (by omega)
  simp [phaseSaved,advancePair,phaseEnd,b,c,d,dotR]

def phaseRow (n z N k : ℕ) := ∑ j ∈ Finset.range (extent N z), phaseSaved n k (z+j)

theorem phaseReduced (n k z N : ℕ) (hn : 0 < n) (hk : k < N) :
    rowTotal jointWork n z (extent N z) k =
      (∑ j ∈ Finset.range (extent N z), residualWork n k (z+j)) +
      phasePass n k z - (phaseRow n z N (k+1) - phaseRow n z N k) := by
  let f (j : ℕ) := phasePass n k ((z+j:ℕ):ℤ)
  have a (j : ℕ) :
      siteWork n k (z+j) =
      residualWork n k (z+j) - (f (j+1)-f j) - (phaseSaved n (k+1) (z+j)-phaseSaved n k (z+j)) := by
    rw [phaseStep]
    simp only [f,Nat.cast_add,Nat.cast_one,add_assoc]
    ring
  have b : f (extent N z) = 0 := phaseQuiet n k hn _ (by unfold extent; omega)
  have c : f 0 = phasePass n k z := rfl
  change (∑ j ∈ Finset.range (extent N z), siteWork n k (z+j)) = _
  simp_rw [a]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_range_sub,b,c,
    Finset.sum_sub_distrib,phaseRow,phaseRow]
  ring

def phaseReturn (n z N : ℕ) :=
  (∑ k ∈ Finset.range N, phasePass n k z) - phaseRow n z N N

theorem phaseFormula (n z N : ℕ) (hn : 0 < n) (hz : 2 < z) :
    outerWork n z N = phaseReturn n z N + integralOn residualWork n z N := by
  have e := Finset.sum_congr (show Finset.range N = Finset.range N from rfl)
    (fun k hk => phaseReduced n k z N hn (Finset.mem_range.mp hk))
  have a : phaseRow n z N 0 = 0 :=
    Finset.sum_eq_zero fun j _ => phaseZero n (z+j) hn (by omega)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_range_sub,a,sub_zero] at e
  rw [outerWork,e,phaseReturn,rowForm]
  ring

end LightDeflection.Receiver
