import LightDeflection.PlanarLine
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def axialWeight (x : Q) (i : CubicSite) :=
  max ‖x.chi i 2‖ ‖x.psi i 2‖

def freeSum (x : Q) (i : CubicSite) :=
  star (x.chi i 2)*residualKick alpha (x.chi i 0) (onC x i 0)
    (bonds i (fun j => x.chi j 0)) +
  star (x.psi i 2)*residualKick beta (x.psi i 0) (onP x i 0) 0

theorem bondRemoval (x : Q) (i : CubicSite) (hc : x.chi i 1 = 0) (hp : x.psi i 1 = 0) :
    star (x.chi i 2)*bonds i (fun j => pullC x i j 0) +
    star (x.psi i 2)*bonds i (fun j => pullP x i j 0) =
    star (x.chi i 2)*bonds i (fun j => x.chi j 0) := by
  simp only [bonds,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  simp [pullC,pullP,adj,hc,hp]
  ring

theorem removeArea (x : Q) (i : CubicSite) (hc : x.chi i 1 = 0) (hp : x.psi i 1 = 0) :
    star (x.chi i 2)*chiDrive x i + star (x.psi i 2)*psiDrive x i = freeSum x i := by
  unfold freeSum chiDrive psiDrive residualKick
  linear_combination 2*(Wave.tick:ℂ)^2 * bondRemoval x i hc hp

theorem driveLower (n m k : ℕ) (hm : m ≤ 2*n) (hk : k ≤ 76*n) :
    let p := testShot 76 n
    let x := p.run (k+1)
    let i := p.station m
    ‖freeSum x i‖ ≤ axialWeight x i * kickSize p m k := by
  intro p x i
  obtain ⟨v,w⟩ := stationExact 76 n m k hm hk
  have g := planarRun n (k+1) (2*m)
  have u : x.chi i 1 = 0 := (congrFun w 1).trans g.1
  have t : x.psi i 1 = 0 := (congrFun v 1).trans g.2
  rw [← removeArea x i u t]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,norm_star,norm_star,kickSize,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end LightDeflection.Receiver
