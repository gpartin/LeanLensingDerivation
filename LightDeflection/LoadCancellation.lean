import LightDeflection.PairedChanges
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology


def cPower (x : Q) (i : CubicSite) := Complex.normSq (x.chi i 0)
def pPower (x : Q) (i : CubicSite) := Complex.normSq (x.psi i 0)
def outsideC (x : Q) (i : CubicSite) :=
  Complex.normSq (x.chi i 1) + Complex.normSq (x.chi i 2)
def outsideP (x : Q) (i : CubicSite) :=
  Complex.normSq (x.psi i 1) + Complex.normSq (x.psi i 2)
def radialLoad (x : Q) (i : CubicSite) := 3*(density (x.chi i)-361)^5/(19:ℝ)^8

/-- The two density terms confined to the measured component. -/
def selfPotential (x : Q) (i : CubicSite) :=
  (2*pPower x i*cPower x i + (pPower x i)^2)/4

def crossLoad (x y : Q) (i : CubicSite) :=
  ((outsideP y i - outsideP x i + (radialLoad y i - radialLoad x i)) *
      (cPower x i + cPower y i) +
    (outsideC y i - outsideC x i + (outsideP y i - outsideP x i)) *
      (pPower x i + pPower y i))/4

def stepLoad (x y : Q) (i : CubicSite) :=
  ((chiLoad y i-chiLoad x i)*Complex.normSq (y.chi i 0 - x.chi i 0) +
   (psiLoad y i-psiLoad x i)*Complex.normSq (y.psi i 0 - x.psi i 0))/4

def remaining (x y : Q) (i : CubicSite) :=
  crossLoad x y i - stepLoad x y i + areaPart x y i

private theorem dotIdentity (a b : ℂ) :
    dotR a b = (Complex.normSq a + Complex.normSq b - Complex.normSq (b-a))/2 := by
  simp [dotR,Complex.normSq_apply,Complex.mul_re]
  ring

theorem loadSplit (x y : Q) (i : CubicSite) :
    pump x y i = (selfPotential y i - selfPotential x i) + remaining x y i := by
  have c (z : Q) : chiLoad z i = pPower z i + outsideP z i + radialLoad z i := by
    simp [chiLoad,density,Fin.sum_univ_three,pPower,outsideP,radialLoad,add_assoc]
  have p (z : Q) : psiLoad z i = cPower z i + outsideC z i + pPower z i + outsideP z i := by
    simp [psiLoad,density,Fin.sum_univ_three,pPower,cPower,outsideP,outsideC,add_assoc]
  unfold pump remaining selfPotential crossLoad stepLoad areaPart
  simp only [dotIdentity,c,p,cPower,pPower]
  ring

def selfMoment (q : History) (j : CubicSite) (n : ℕ) :=
  ∑ i ∈ screen j, arm (lateral j) i * selfPotential (q n) i

theorem telescoping (q : History) (j : CubicSite) (N : ℕ) :
    changeSum q j N = selfMoment q j (N+2) - selfMoment q j 2 +
      ∑ n ∈ Finset.range N, layerSum q j remaining n := by
  have step (n : ℕ) : layerSum q j pump n =
      (selfMoment q j (n+3) - selfMoment q j (n+2)) + layerSum q j remaining n := by
    simp only [layerSum,loadSplit,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      selfMoment]
  change (∑ n ∈ Finset.range N, layerSum q j pump n) = _
  simp_rw [step]
  rw [Finset.sum_add_distrib,Finset.sum_range_sub (fun n => selfMoment q j (n+2))]

theorem startEmpty {q : History} {j : CubicSite} {s : ℝ} {u : ℂ}
    (t : Starting q j s u) (hb : Bath (Stage2.history s)) : selfMoment q j 2 = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  simp [selfPotential,pPower,(silentEnd t hb hi).2.2.2.1]

end LightDeflection.Dynamic
