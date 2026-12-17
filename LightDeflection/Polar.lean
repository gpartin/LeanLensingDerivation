import LightDeflection.Moment
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology


def linkPair (x y : Q) (i j : CubicSite) :=
  dotR (pullC x i j 0) (y.chi i 0) + dotR (pullP x i j 0) (y.psi i 0)

def polarization (x y : Q) (i : CubicSite) :=
  dotR (onC x i 0) (y.chi i 0)/2 + dotR (onP x i 0) (y.psi i 0)/2 +
    ∑ d : C19Neighbor, c19Weight d *
      ((linkPair x y i (nb i d) + linkPair x y (nb i d) i)/2 - linkPair x y i i)

def directPair (x y : Q) (i : CubicSite) :=
  ∑ d : C19Neighbor, c19Weight d *
    ((dotR (x.chi (nb i d) 0) (y.chi i 0) + dotR (x.chi i 0) (y.chi (nb i d) 0))/2 -
      dotR (x.chi i 0) (y.chi i 0))

def nonlinearPair (x y : Q) (i : CubicSite) := polarization x y i - directPair x y i
def drift (x y : Q) (i : CubicSite) := nonlinearPair x y i - nonlinearPair y x i

theorem directSymm (x y : Q) (i : CubicSite) : directPair x y i = directPair y x i := by
  have sym (a b) : dotR a b = dotR b a := by simp [dotR,Complex.mul_re]; ring
  unfold directPair
  apply Finset.sum_congr rfl
  intro d _
  rw [sym (x.chi (nb i d) 0),sym (x.chi i 0) (y.chi (nb i d) 0),sym (x.chi i 0) (y.chi i 0)]
  ring

theorem driftEq (x y : Q) (i : CubicSite) :
    drift x y i = polarization x y i - polarization y x i := by
  rw [drift,nonlinearPair,nonlinearPair,directSymm x y]
  ring

private theorem dotDiff (a b c : ℂ) : dotR a (b-c) = dotR a b - dotR a c := by
  simp [dotR,mul_sub]

theorem polarWork (q : History) (n : ℕ) (i : CubicSite) :
    localWork q n 0 i = polarization (q (n+1)) (q (n+2)) i -
      polarization (q (n+1)) (q n) i := by
  simp only [localWork,polarization,linkPair,feed,dc,dp,dotDiff]
  rw [add_sub_add_comm,add_sub_add_comm,← Finset.sum_sub_distrib]
  simp only [sub_div]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  ring

/-- A signed two-layer bookkeeping quantity. No positivity is assumed. -/
def balanceMoment (q : History) (b : ℤ) (D : Patch) (n : ℕ) :=
  moment q b D n - ∑ i ∈ D, arm b i * polarization (q n) (q (n+1)) i
def crossingCost (q : History) (b : ℤ) (D : Patch) (n : ℕ) :=
  boundaryMoment q b D n + 2 * ∑ i ∈ D, arm b i * drift (q n) (q (n+1)) i

theorem polarStep {q : History} (hq : Stage1.FreelyEvolves Wave.tick q)
    (b : ℤ) (D : Patch) (n : ℕ) :
    (∑ i ∈ D, reading q n 0 i sideways) + crossingCost q b D n =
      2 * (balanceMoment q b D (n+1) - balanceMoment q b D n) := by
  have t := momentStep hq b D n
  unfold exchange localMoment at t
  simp only [polarWork,mul_sub,Finset.sum_sub_distrib] at t
  simp only [balanceMoment,crossingCost,driftEq,mul_sub,Finset.sum_sub_distrib]
  linarith only [t]

theorem polarWindow {q : History} (hq : Stage1.FreelyEvolves Wave.tick q)
    (b : ℤ) (D : Patch) (N : ℕ) :
    window q D N 0 sideways + ∑ n ∈ Finset.range N, crossingCost q b D n =
      2*(balanceMoment q b D N - balanceMoment q b D 0) := by
  rw [window,← Finset.sum_add_distrib]
  simp_rw [polarStep hq b D]
  rw [← Finset.mul_sum,Finset.sum_range_sub]

end LightDeflection.Dynamic
