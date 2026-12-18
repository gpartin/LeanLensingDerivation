import LightDeflection.MirrorOnset
import LightDeflection.KickMemory

/-! Apply the time-domain estimates to the native V1 launch. -/
noncomputable section
namespace LightDeflection.Dynamic.Screen
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology Memory

/-- Select either of the two vector fields and a component. -/
inductive Channel where
  | chi
  | psi

def value (c : Channel) (u : Q) (i : CubicSite) (k : Fin 3) : ℂ :=
  match c with
  | .chi => u.chi i k
  | .psi => u.psi i k

def push (c : Channel) (u : Q) (i : CubicSite) (k : Fin 3) : ℂ :=
  match c with
  | .chi => kickC (u.psi i) (u.chi i) (lap (W u) i) (lap u.chi i) k
  | .psi => kickP (u.psi i) (u.chi i) (lap (W u) i) k

/-- Time zero here is the second input layer. -/
def splitField (c : Channel) (q : History) (i m : CubicSite) (k : Fin 3) (n : ℕ) :=
  value c (q (n+1)) i k - value c (q (n+1)) m k

def splitKick (c : Channel) (q : History) (i m : CubicSite) (k : Fin 3) (n : ℕ) :=
  (Wave.tick:ℂ)^2 * (push c (q (n+2)) i k - push c (q (n+2)) m k)

theorem fieldLaw (c : Channel) {q : History} (hq : Stage1.FreelyEvolves Wave.tick q)
    (i m : CubicSite) (k : Fin 3) :
    Driven (splitField c q i m k) (splitKick c q i m k) := by
  intro n
  have a (u : CubicSite) : value c (q (n+3)) u k =
      2 * value c (q (n+2)) u k - value c (q (n+1)) u k +
        (Wave.tick:ℂ)^2 * push c (q (n+2)) u k := by
    rw [show n+3 = n+1+2 by omega,forced hq]
    cases c <;> rfl
  unfold speed splitField splitKick
  rw [show n+1+1+1 = n+3 by rfl,a i,a m]
  ring

variable (a : Launch) (e : ℝ) (j : CubicSite) (d : C19Neighbor)

def gapAt (c : Channel) (s : ℝ) :=
  splitField c (along a e j s) (endSite j d) (endSite j (flipDir d)) 0

def kickAt (c : Channel) (s : ℝ) :=
  splitKick c (along a e j s) (endSite j d) (endSite j (flipDir d)) 0

theorem actualLaw (c : Channel) (s : ℝ) :
    Driven (gapAt a e j d c s) (kickAt a e j d c s) :=
  fieldLaw c (launched a e (tandem j) (depth j) s) _ _ _

theorem atRest {s : ℝ} (hb : Bath (Stage2.history s)) (hd : d ∈ outerThree) (c : Channel) :
    gapAt a e j d c s 0 = 0 ∧ gapAt a e j d c s 1 = 0 := by
  have h := (outerFacts hd).1
  have p := beforeSignal a e j d hb h
  have r := beforeSignal a e j (flipDir d) hb ((flipFacts d).1.trans h)
  cases c
  · exact ⟨sub_eq_zero.mpr (p.1.1.trans r.1.1.symm),sub_eq_zero.mpr (p.2.1.trans r.2.1.symm)⟩
  · exact ⟨sub_eq_zero.mpr (p.1.2.2.1.trans r.1.2.2.1.symm),
      sub_eq_zero.mpr (p.2.2.2.1.trans r.2.2.2.1.symm)⟩

/-- No geometric forcing hypothesis in the obstruction. -/
theorem noRapidTail (hj : 2 ≤ lateral j) (hd : d ∈ outerThree) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, Tendsto (gapAt a e j d .chi s) atTop (𝓝 0) →
      ∃ n : ℕ, 0 < n ∧ ‖gapAt a e j d .chi s 2‖ * (3/5:ℝ)^n <
        ‖kickAt a e j d .chi s n‖ := by
  filter_upwards [chiSplit a e j d hj hd,environment.filter_mono nhdsWithin_le_nhds]
    with s split env
  have z := atRest a e j d env.1 hd .chi
  have ne : gapAt a e j d .chi s 2 ≠ 0 :=
    sub_ne_zero.mpr (show firstChi a e j d s ≠ firstChi a e j (flipDir d) s from split)
  exact slowKick (actualLaw a e j d .chi s) z.1 z.2 ne

theorem actualRate {s D r : ℝ} (hb : Bath (Stage2.history s)) (hd : d ∈ outerThree)
    (c : Channel) (hr : 0 ≤ r) (lt : r < 1)
    (force : ∀ n, ‖kickAt a e j d c s n‖ ≤ D * (1-r)^2 * r^n)
    (v : Tendsto (impulse (kickAt a e j d c s)) atTop (𝓝 0))
    (m : Tendsto (Memory.moment (kickAt a e j d c s)) atTop (𝓝 0)) :
    ∀ n, ‖gapAt a e j d c s n‖ ≤ D * r^n := by
  have z := atRest a e j d hb hd c
  have h := actualLaw a e j d c s
  exact envelope h ((fadeIff h z.1 z.2 hr lt force).mpr ⟨v,m⟩) hr lt force

end LightDeflection.Dynamic.Screen
