import LightDeflection.PushGravity
import LightDeflection.PushInertia
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

/-- Independent real transverse amplitudes without a change of axial data. -/
def varied (A : Patch) (x f : Shape) (s : ℝ) :=
  evolve (1/19) ⟨(priorPair A x 1 s).psi, fun k => (priorPair A x (f k) s).chi k⟩
    (history s 1)

variable (A : Patch) (x f : Shape) {s : ℝ}

theorem variedDressed (h : Bath (history s)) :
    Dressed (varied A x f s) (history s) A := by
  refine ⟨free _ _ _,h.free,h.axis,?_⟩
  intro k hk
  simp [same,varied,evolve,priorPair,hk]

theorem variedLocal (s : ℝ) (k : CubicSite) :
    same (varied A x f s 2) (launchPair A x (f k) s 2) k :=
  locality (1/19) (a := varied A x f s 0) (b := launchPair A x (f k) s 0)
    (x := history s 1) (y := history s 1) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ (fun _ => ⟨rfl,rfl⟩)

theorem variedArea (s : ℝ) (k : CubicSite) :
    W (varied A x f s 2) k = W (launchPair A x (f k) s 2) k := by
  have d := variedLocal A x f s k
  rw [W,W,d.1,d.2]

theorem variedTogether (i : CubicSite) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ n ≤ 2, cloudExcess (varied A x f s) (history s) n i =
      excess (varied A x f s) (history s) n i := by
  filter_upwards [environment,together A x (f i) i] with s h t
  have b := variedDressed A x f h.1
  have z : spring (varied A x f s 2) i = 0 := by
    apply smoothSpring _ (LeanMetric.alpha^2) (fun l => if l ∈ A then f l else 0)
      (fun l => rad s l + if l ∈ A then supplement l s else 0)
    intro l
    rw [(variedLocal A x f s l).2,(followPair A x (f l) h.1 l).2]
    by_cases m : l ∈ A <;> simp [m]
  have y : spring (history s 2) i = 0 := by
    apply smoothSpring _ (LeanMetric.alpha^2) (fun _ => 0) (rad s)
    intro l
    funext k
    fin_cases k <;> simp [(h.1.axis 2 l).1,(h.1.axis 2 l).2.1,clockMatch,axialC]
  have m := separationStep b 0 i
  have w := separationStep b 1 i
  have same1 : varied A x f s 1 = history s 1 := rfl
  have init : cloudExcess (varied A x f s) (history s) 0 i =
      excess (varied A x f s) (history s) 0 i := t 0 (by decide)
  rw [same1] at m
  rw [z,y] at w
  intro n hn
  interval_cases n <;> linarith

def variedPath (i j : CubicSite) (u f : Shape) (p s : ℝ) :=
  center u {i,j} (varied {i,j} (driveAt j p) f s) (history s)

variable {i j : CubicSite} {u : Shape}

theorem productLaw (e : Link i j) (hi : i ≠ 0) (hj : j ≠ 0)
    (hu : u j-u i = 1) (p : ℝ) :
    ∀ᶠ s : ℝ in 𝓝 0, accel (variedPath i j u f p s) 0 =
      (f i * f j) * acceleration i j u 1 p s := by
  let x := driveAt j p
  filter_upwards [environment,onPair {i,j} x (f i) i (by simp) hi,
    onPair {i,j} x (f j) j (by simp) hj,chargePair e x 1,dynamics e hi hj hu 1 p]
    with s h l r d b
  let q := varied {i,j} x f s
  have off : ∀ k, k ∉ ({i,j} : Patch) → W (q 2) k = 0 := by
    intro k hk
    rw [show W (q 2) k = _ from variedArea _ _ _ s k,noOuter _ _ _ h.1 k hk]
  have c : amount {i,j} q (history s) = (dose i s + dose j s)/(1/19) := d
  have v : flow (q 2) i j = (f i * f j) * linkFlow i j 1 p s := by
    unfold q
    rw [flowArea,variedArea,variedArea,l,r]
    simp [linkFlow,x,driveAt,e.ne,beat,Fin.sum_univ_succ,Complex.mul_im,Complex.mul_re,strength]
    ring
  obtain ⟨z,y⟩ := shortCenter (variedDressed {i,j} x f h.1) e rfl off u
  rw [c,v,hu] at y
  rw [variedPath,accel,show ∀ a b c : ℝ, a-2*b+c=(a-b)-(b-c) by intros; ring,
    y,z,sub_self,sub_zero,H,b.2.2,linkAccel]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring


theorem productCalibration (e : Link i j) (hi : i ≠ 0) (hj : j ≠ 0)
    (hu : u j-u i = 1) (hf : f i * f j ≠ 0) :
    deriv (fun s => accel (variedPath i j u f 0 s) 0) 0 /
      deriv (fun p => accel (variedPath i j u f p 0) 0 / 19) 0 =
        deriv (restDifference i j) 0 := by
  have g := ((sourceSlope e hi hj hu 1).const_mul (f i*f j)).congr_of_eventuallyEq
    (show (fun s => accel (variedPath i j u f 0 s) 0) =ᶠ[𝓝 0]
      (fun s => (f i*f j) * acceleration i j u 1 0 s) from productLaw f e hi hj hu 0)
  have v : (fun p => accel (variedPath i j u f p 0) 0 / 19) =
      (fun p => (f i*f j) * speedAfter i j u 1 p 0) := by
    funext p
    obtain ⟨_,b,c⟩ := (dynamics e hi hj hu 1 p).self_of_nhds
    rw [(productLaw f e hi hj hu p).self_of_nhds,b,c,mul_div_assoc]
  rw [v,g.deriv,((sourceFreePush e hi hj hu 1).const_mul (f i*f j)).deriv,
    mul_div_mul_left _ _ hf,← calibrated e hi hj hu (a := 1) one_ne_zero,
    (sourceSlope e hi hj hu 1).deriv,(sourceFreePush e hi hj hu 1).deriv]

theorem oppositeRelease {j : CubicSite} (h : 0 < lateral j) (hf : f (outward j)*f j < 0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, accel (variedPath (outward j) j inwardChart f 0 s) 0 < 0 := by
  obtain ⟨hi,hj,_⟩ := nearer h
  obtain ⟨e,u⟩ := radialLink j
  filter_upwards [inwardRelease h one_ne_zero,(productLaw f e hi hj u 0).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))] with s y c
  rw [c]
  exact mul_neg_of_neg_of_pos hf y

end LightDeflection.Matter
