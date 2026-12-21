import LightDeflection.PushLaunch
import LightDeflection.PushCount
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

def driveAt (j : CubicSite) (p : ℝ) : Shape := fun k => if k = j then p else 0
def strength (a : ℝ) (i : CubicSite) (s : ℝ) :=
  2 * a * Real.sqrt (pop s i) * pitch i s

theorem offPair (A : Patch) (x : Shape) (a : ℝ) {s : ℝ} (h : Bath (history s))
    (l : CubicSite) (hl : l ∉ A) : same (launchPair A x a s 2) (history s 2) l := by
  have d := pairDressed A x a h
  rw [show launchPair A x a s 2 = _ from forced d.body 0,
    show history s 2 = _ from forced d.background 0]
  exact locality _ (d.support l hl).1 ⟨rfl,rfl⟩ (fun _ => ⟨rfl,rfl⟩)

theorem noOuter (A : Patch) (x : Shape) (a : ℝ) {s : ℝ} (h : Bath (history s))
    (l : CubicSite) (hl : l ∉ A) : W (launchPair A x a s 2) l = 0 :=
  axialArea (toAxial (offPair A x a h l hl) (h.axis _ _))

theorem phasor (i : CubicSite) (s p : ℝ)
    (hs : 0 < 1 - turn i s ^2) :
    tuned i s ^ 2 - 1 + ↑(2*pitch i s*p)*tuned i s =
    ↑(2*pitch i s) * tuned i s * (Complex.I + (p:ℂ)) := by
  have t : pitch i s ^2 = 1 - turn i s ^2 := Real.sq_sqrt hs.le
  apply Complex.ext <;> simp [tuned,pow_two,Complex.mul_re,Complex.mul_im]
  · nlinarith
  · ring

theorem onPair (A : Patch) (x : Shape) (a : ℝ) (i : CubicSite) (hi : i ∈ A)
    (ni : i ≠ 0) :
    ∀ᶠ s : ℝ in 𝓝 0, W (launchPair A x a s 2) i =
      ![0,↑(strength a i s)*tuned i s*(Complex.I + ↑(x i)),0] := by
  have c : ContinuousAt (fun s => 1-turn i s ^2) 0 :=
    ((turnSlope i ni).pow 2).const_sub 1 |>.continuousAt
  have pos : 0 < 1-turn i 0 ^2 := by rw [turnZero,sinLaw]; linarith [rangeU.1]
  filter_upwards [environment,bathMatter i 1,bathMatter i 2,
    c.eventually (lt_mem_nhds pos)] with s h b d w
  obtain ⟨p,r⟩ := followPair A x a h.1 i
  funext k
  fin_cases k <;> simp [W,wedge,p,r,hi,offsetP,b,d,strength]
  have t := phasor i s (x i) w
  push_cast at t
  linear_combination (a:ℂ)*(Real.sqrt (pop s i):ℂ)*t

def linkFlow (i j : CubicSite) (a p s : ℝ) :=
  strength a i s * strength a j s / 361 *
    (p * (beat i j s).re - (beat i j s).im)

theorem onLink {i j : CubicSite} (e : Link i j) (hi : i ≠ 0) (hj : j ≠ 0) (a p : ℝ) :
    ∀ᶠ s : ℝ in 𝓝 0,
      flow (launchPair {i,j} (driveAt j p) a s 2) i j = linkFlow i j a p s := by
  filter_upwards [onPair {i,j} (driveAt j p) a i (by simp) hi,
    onPair {i,j} (driveAt j p) a j (by simp) hj] with s l r
  rw [flowArea,l,r]
  simp [linkFlow,driveAt,e.ne,beat,Fin.sum_univ_succ,Complex.mul_im,Complex.mul_re]
  ring

end LightDeflection.Matter
