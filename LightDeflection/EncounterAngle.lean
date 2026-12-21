import LightDeflection.EncounterScan
noncomputable section
namespace LightDeflection.EmptyFar
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000

open LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes

/-- At positive impact i₁-i₂ the inward direction is minus sideways. -/
def inAxis (d : C19Neighbor) := -sideways d
abbrev AxisRead := C19Neighbor → ℝ
variable (a : Launch) (e : ℝ) (A : Patch)

def raw (q : ℕ → Q) (t : ℤ) (w : AxisRead) (N : ℕ) :=
  ∑ n ∈ Finset.range N, layerFlow A q t w n

def baseSum (t : ℤ) (w : AxisRead) (N : ℕ) :=
  raw A (run a e A 0) t w N

def delta (t : ℤ) (w : AxisRead) (n : ℕ) :=
  deriv (fun s => layerFlow A (run a e A s) t w n) 0

def changeSum (t : ℤ) (w : AxisRead) (N : ℕ) :=
  ∑ n ∈ Finset.range N, delta a e A t w n

theorem signedRecord (t : ℤ) (w : AxisRead) (N : ℕ) :
    HasDerivWithinAt (fun s => raw A (finiteWave a e A s) t w N)
      (changeSum a e A t w N) (Set.Ici 0) 0 := by
  have u := HasDerivAt.fun_sum (u:=Finset.range N) fun n _ =>
    (smoothLayer a e A t w n).hasDerivAt
  apply u.hasDerivWithinAt.congr
  · intro s hs
    exact Finset.sum_congr rfl fun n _ => actualLayer a e A t w n s hs
  · exact Finset.sum_congr rfl fun n _ => actualLayer a e A t w n 0 le_rfl

def bearingAt (q : ℕ → Q) (t : ℤ) (N : ℕ) :=
  Real.arctan (raw A q t inAxis N / raw A q t forward N)

def rotationRate (x y u v : ℝ) := (x*v-y*u)/(x^2+y^2)

def turnRate (t : ℤ) (N : ℕ) :=
  rotationRate (baseSum a e A t forward N) (baseSum a e A t inAxis N)
    (changeSum a e A t forward N) (changeSum a e A t inAxis N)

theorem bearingSlope (t : ℤ) (N : ℕ) (h : 0 < baseSum a e A t forward N) :
    HasDerivWithinAt (fun s => bearingAt A (finiteWave a e A s) t N)
      (turnRate a e A t N) (Set.Ici 0) 0 := by
  have eq (w) : raw A (finiteWave a e A 0) t w N = baseSum a e A t w N :=
    Finset.sum_congr rfl fun n _ => actualLayer a e A t w n 0 le_rfl
  have m := (signedRecord a e A t inAxis N).div (signedRecord a e A t forward N)
    ((eq forward).trans_ne h.ne')
  have b := (Real.hasDerivAt_arctan _).comp_hasDerivWithinAt (0:ℝ) m
  simp only [Pi.div_apply,eq] at b
  convert b using 1
  · rfl
  · unfold turnRate rotationRate
    have pos : 0 < (baseSum a e A t forward N)^2 + (baseSum a e A t inAxis N)^2 := by positivity
    field_simp

def deflected (p q : ℤ) (N : ℕ) (s : ℝ) :=
  (bearingAt A (finiteWave a e A s) q N - bearingAt A (finiteWave a e A s) p N) -
  (bearingAt A (finiteWave a e A 0) q N - bearingAt A (finiteWave a e A 0) p N)

theorem netSlope (p q : ℤ) (N : ℕ)
    (hp : 0 < baseSum a e A p forward N) (hq : 0 < baseSum a e A q forward N) :
    HasDerivWithinAt (deflected a e A p q N)
      (turnRate a e A q N - turnRate a e A p N) (Set.Ici 0) 0 :=
  ((bearingSlope a e A q N hq).sub (bearingSlope a e A p N hp)).sub_const _

end LightDeflection.EmptyFar
