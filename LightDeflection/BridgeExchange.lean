import LightDeflection.ThirdDrive
noncomputable section
namespace LightDeflection.Dynamic.Links
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- The direct χ force from one of the eighteen neighbors. -/
def spring (x : Q) (i : CubicSite) (v : C19Neighbor) :=
  2 * (c19Weight v:ℂ) * (x.chi (nb i v) 0 - x.chi i 0)

def restForce (x : Q) (i : CubicSite) (v : C19Neighbor) :=
  onC x i 0 + 2 * bonds i (fun l => -adj (x.psi i) (W x l) 0 / 361) +
    ∑ r ∈ Finset.univ.erase v, spring x i r

theorem forceSplit (x : Q) (i : CubicSite) (v : C19Neighbor) :
    Screen.push .chi x i 0 = restForce x i v + spring x i v := by
  rw [Screen.push,(decompose x i 0).1,restForce,add_assoc,
      Finset.sum_erase_add _ _ (Finset.mem_univ v),add_assoc]
  congr 1
  simp only [bonds,pullC,spring,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  ring

def exchange (x : Q) (i : CubicSite) (v : C19Neighbor) :=
  c19Weight v ^ 2 * (cPower x (nb i v) - cPower x i) / 361

def surrounding (x : Q) (i : CubicSite) (v : C19Neighbor) :=
  c19Weight v * (dotR (x.chi (nb i v) 0) (restForce x i v) -
    dotR (x.chi i 0) (restForce x (nb i v) (c19Reverse v))) / 722

private theorem directAlgebra (a b f g : ℂ) (w : ℝ) :
    w * (dotR b (f + 2*(w:ℂ)*(b-a)) - dotR a (g + 2*(w:ℂ)*(a-b))) / 722 =
    w^2 * (Complex.normSq b - Complex.normSq a)/361 + w * (dotR b f - dotR a g)/722 := by
  simp [dotR,Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
  ring

theorem driveSplit (x : Q) (i : CubicSite) (v : C19Neighbor) :
    drive x i v = exchange x i v + surrounding x i v := by
  rw [drive,forceSplit x i v,forceSplit x (nb i v) (c19Reverse v),spring,spring,
    weightBack,reverseSite]
  exact directAlgebra _ _ _ _ _

theorem bridge (x : Q) (j : CubicSite) {d : C19Neighbor} (hd : d ∈ outerThree) :
    duo j d 15 (exchange x) =
      4 * (cPower x (endSite j (flipDir d)) - cPower x (endSite j d)) / 361 := by
  have step : nb (endSite j (flipDir d)) (flipDir 15) = endSite j d := by
    rw [← across j hd,← show c19Reverse 15 = flipDir 15 by decide, reverseSite]
  rw [duo,exchange,exchange,step,across j hd,keepWeight,show sideways 15 = 2 by
    norm_num [sideways,c19Coord],show c19Weight 15 = 1 by norm_num [c19Weight]]
  ring

end LightDeflection.Dynamic.Links
