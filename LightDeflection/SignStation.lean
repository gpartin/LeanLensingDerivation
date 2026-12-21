import LightDeflection.SignDepth
noncomputable section
namespace LightDeflection.Interference
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance LeanMetric
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming LightDeflection.PulseSpeed LightDeflection.Receiver
open LightDeflection.Marker LightDeflection.MaxwellReuse
set_option maxHeartbeats 1200000

def diffPull (x y : Q) (i j : CubicSite) := pullC x i j 0 - pullC y i j 0

theorem commonDrive (n : ℕ) (x y : Q) (i : CubicSite) (h : same x y i) :
    Marker.drive n x i - Marker.drive n y i =
      Dynamic.gain * ∑ d, (c19Weight d:ℂ) * diffPull x y i (nb i d) := by
  have a : onC x i 0 = onC y i 0 := by rw [onC,onC,h.1,h.2]
  have b : pullC x i i 0 = pullC y i i 0 := by simp only [pullC,W,h.1,h.2]
  have e : bonds i (fun j => pullC x i j 0) - bonds i (fun j => pullC y i j 0) =
      ∑ d, (c19Weight d:ℂ) * diffPull x y i (nb i d) := by
    rw [bonds,bonds,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    rw [b,diffPull]
    ring
  rw [← e,Marker.drive,Marker.drive,residualKick,residualKick,h.2,a,Dynamic.gain]
  ring

theorem stencil (i : CubicSite) (f : CubicSite → ℂ) (u : ℂ)
    (quiet : ∀ d, depth i ≤ depth (nb i d) → f (nb i d) = 0)
    (near : ∀ d, depth (nb i d) = depth i-1 → f (nb i d) = u) :
    ∑ d, (c19Weight d:ℂ) * f (nb i d) = 8*u + f (back i) := by
  let a (d : C19Neighbor) : ℂ :=
    if c19Coord 1 d + c19Coord 2 d = -1 then (c19Weight d:ℂ) else 0
  have total : ∑ d, a d = 8 := by
    norm_num [a,C19Neighbor,Fin.sum_univ_succ,c19Weight,c19Coord]
  have split (d : C19Neighbor) : (c19Weight d:ℂ) * f (nb i d) =
      a d * u + if d = 14 then f (back i) else 0 := by
    by_cases h : d = 14
    · subst d; norm_num [a,c19Coord,c19Weight,back]
    have z := (Dynamic.bounds d).2.2 h
    by_cases r : c19Coord 1 d + c19Coord 2 d = -1
    · rw [near d (by rw [stepDepth];omega)]
      simp [a,r,h]
    · rw [quiet d (by rw [stepDepth];omega)]
      simp [a,r,h]
  simp only [split,Finset.sum_add_distrib,← Finset.sum_mul,total,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]

def farInput (n k : ℕ) :=
  let i := site n (k+1)
  diffPull (sample n false 0 (k+2)) (sample n true 0 (k+2)) i (back i)

theorem stationStart (n k : ℕ) (h : k+1 ≤ 2*n) :
    Marker.delta n (k+1) 0 (k+1) =
    8*firstChi n (k+1) + Dynamic.gain * farInput n k := by
  let i := site n (k+1)
  let x := sample n false 0 (k+2)
  let y := sample n true 0 (k+2)
  have z : depth i = 2*((k:ℤ)+1) := by rw [siteDepth];push_cast; rfl
  have a : same x y i := (commonLayers n 0 (k+1) i (by omega)).2
  have quiet (d : C19Neighbor) (hz : depth i ≤ depth (nb i d)) :
      diffPull x y i (nb i d) = 0 := by
    have e : same x y (nb i d) := (commonLayers n 0 (k+1) _ (by omega)).2
    simp only [diffPull,pullC,W,a.1,e.1,e.2,sub_self]
  have near (d : C19Neighbor) (hz : depth (nb i d) = depth i-1) :
      diffPull x y i (nb i d) = firstChi n k + returning n k := by
    have t (rev : Bool) := (sameColumn n (k+1) rev (nb i d) (point k)
      (withinGuard (siteGuard n k h) d) (pointGuard n k h) (by rw [pointDepth];omega)).2
    have f : alike x (nb i d) (point k) := t false
    have g : alike y (nb i d) (point k) := t true
    have b : x.psi i 1 = 0 ∧ x.psi i 2 = massAxis k := stationAxes n k h
    change diffPull x y i (nb i d) = x.chi (point k) 0 - y.chi (point k) 0 +
      star (massAxis k) * (W x (point k) 1 - W y (point k) 1)/361
    simp [diffPull,pullC,W,adj,← a.1,b.1,b.2,f.1,f.2,g.1,g.2]
    ring
  change Marker.drive n x i - Marker.drive n y i = _
  rw [commonDrive n x y i a,stencil i _ _ quiet near,(alongStep n k).1]
  change Dynamic.gain * (8 * (firstChi n k + returning n k) + farInput n k) = _
  ring

end LightDeflection.Interference
