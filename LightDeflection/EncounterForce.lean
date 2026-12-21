import LightDeflection.EncounterReg
noncomputable section
namespace LightDeflection.EmptyFar
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000

open LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes


def tangent (q : ℝ → Q) (i : CubicSite) (k : Fin 3) :=
  deriv (fun s => (q s).chi i k) 0

def drive (q : Q) (i : CubicSite) (k : Fin 3) :=
  -(density (q.psi i):ℂ) * q.chi i k + ((2/361:ℝ):ℂ)*adj (q.psi i) (lap (W q) i) k

def well (q : Q) (i : CubicSite) := 3*(density (q.chi i)-361)^5/19^8

def wellRate (q : ℝ → Q) (i : CubicSite) :=
  3*(5*(density ((q 0).chi i)-361)^4 *
    ∑ k, 2 * dotR ((q 0).chi i k) (tangent q i k))/19^8

theorem rateLaw {q : ℝ → Q} (h : regular q) (i : CubicSite) :
    HasDerivAt (fun s => well (q s) i) (wellRate q i) 0 := by
  have d : HasDerivAt (fun s => density ((q s).chi i))
      (∑ k, 2 * dotR ((q 0).chi i k) (tangent q i k)) 0 :=
    by simpa [density,Fin.sum_univ_succ,add_assoc,tangent] using!
        HasDerivAt.fun_sum (u:=Finset.univ) (fun k _ => squaredResponse (h.1 i k).hasDerivAt)
  convert ((((d.sub_const 361).pow 5).const_mul 3).div_const (19^8)) using 1
  all_goals norm_num [well,wellRate]

theorem driveLaw {q : ℝ → Q} (h : regular q) (i : CubicSite) (k : Fin 3) :
    HasDerivAt (fun s : ℝ => (s:ℂ)*drive (q s) i k) (drive (q 0) i k) 0 := by
  have w := lapSmooth (x:=fun s => W (q s)) (areaSmooth h)
  have p := densitySmooth (x:=fun s => (q s).psi i) (h.2 i)
  have c := h.1 i k
  have v := adjSmooth (x:=fun s => (q s).psi i) (y:=fun s => lap (W (q s)) i) (h.2 i) (w i) k
  have m : DifferentiableAt ℝ (fun s => drive (q s) i k) 0 := by unfold drive; fun_prop
  simpa using! ((hasDerivAt_id' (0:ℝ)).ofReal_comp.fun_mul m.hasDerivAt)

def impulse (q : ℝ → Q) (i : CubicSite) (k : Fin 3) :=
  -((wellRate q i:ℂ)*(q 0).chi i k + (well (q 0) i:ℂ)*tangent q i k) +
    drive (q 0) i k - 2*lap (tangent q) i k

theorem slopeLaw {x q : ℝ → Q} (g : regular x) (h : regular q)
    (i : CubicSite) (k : Fin 3) :
    tangent (fun s => normalizedStep s (x s) (q s)) i k =
      2*tangent q i k - tangent x i k + (Wave.tick:ℂ)^2*impulse q i k := by
  have l : HasDerivAt (fun s => lap (q s).chi i k) (lap (tangent q) i k) 0 :=
    HasDerivAt.fun_sum (u:=Finset.univ) fun d _ =>
      ((h.1 i k).hasDerivAt.fun_sub (h.1 (nb i d) k).hasDerivAt).const_mul (c19Weight d:ℂ)
  have c := (h.1 i k).hasDerivAt
  have d := ((((rateLaw h i).ofReal_comp.fun_mul c).neg.fun_add (driveLaw h i k)).fun_sub
    (l.const_mul 2))
  have z := (((c.const_mul 2).fun_sub (g.1 i k).hasDerivAt).fun_add
    (d.const_mul ((Wave.tick:ℂ)^2)))
  apply HasDerivAt.deriv
  convert z using 1
  funext s
  simp only [normalizedStep,drive,well,Pi.neg_apply]
  push_cast
  ring
  rfl

end LightDeflection.EmptyFar
