import LightDeflection.BodyQuiet
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

/-- e and v are the departures of the two transverse amplitude derivatives
from (beta^n,0). Their common forcing uses the full linearized wedge. -/
abbrev ResponseField := ℕ → CubicSite → ℝ → ℂ

def correction (e v : ResponseField) (n : ℕ) (i : CubicSite) (s : ℝ) :=
  axialP n i s * v n i s - axialC n i s * e n i s

def forcing (e v : ResponseField) (n : ℕ) (i : CubicSite) (s : ℝ) :=
  sheetLap i n s + stencil (correction e v n) i s

/-- The two amplitude-linearized equations in the harmonic exterior.
There is no constraint on the initial errors off the prepared patch. -/
structure Tangent (e v : ResponseField) (A : Patch) : Prop where
  init : ∀ i ∈ A, i ≠ 0 → silent (e 0 i) ∧ silent (v 0 i) ∧ silent (e 1 i) ∧ silent (v 1 i)
  matter : ∀ n i, i ≠ 0 → ∀ s, e (n+2) i s =
    ↑(2*turn i s) * e (n+1) i s - e n i s +
    (2/361^2:ℂ) * (star (axialC (n+1) i s) * forcing e v (n+1) i s)
  cloud : ∀ n i, i ≠ 0 → ∀ s, v (n+2) i s =
    (2-(K:ℂ)/361) * v (n+1) i s - v n i s -
    (2/361:ℂ) * stencil (v (n+1)) i s -
    (2/361^2:ℂ) * (star (axialP (n+1) i s) * forcing e v (n+1) i s)

/-- Every site required down to the two initial time layers is on
the matched plateau and away from the source. -/
def safe (A : Patch) : ℕ → CubicSite → Prop
  | 0, i => i ∈ A ∧ i ≠ 0
  | n+1, i => safe A n i ∧ ∀ d, safe A n (nb i d)

theorem safeOff {A : Patch} {n : ℕ} {i : CubicSite} (a : safe A n i) : i ≠ 0 := by
  induction n with
  | zero => exact a.2
  | succ n ih => exact ih a.1

theorem quietCorrection {e v : ResponseField} {n : ℕ} {i : CubicSite}
    (a : silent (e n i) ∧ silent (v n i)) : silent (correction e v n i) :=
  (a.2.byField (smoothP n i)).sub (a.1.byField (smoothC n i))

theorem quietCone {A : Patch} {e v : ResponseField} (t : Tangent e v A)
    (n : ℕ) (i : CubicSite) (a : safe A n i) :
    (silent (e n i) ∧ silent (v n i)) ∧ (silent (e (n+1) i) ∧ silent (v (n+1) i)) := by
  induction n generalizing i with
  | zero =>
    obtain ⟨u,w,p,q⟩ := t.init i a.1 a.2
    exact ⟨⟨u,w⟩,p,q⟩
  | succ n ih =>
    obtain ⟨old,now⟩ := ih i a.1
    have near (d) := (ih _ (a.2 d)).2
    have hi := safeOff a
    have l : silent (sheetLap i (n+1)) :=
      ⟨sheetFlat _ _,sheetHarmonic _ hi (fun d => safeOff (a.2 d))⟩
    have z : silent (forcing e v (n+1) i) :=
      l.add (quietLap i (quietCorrection now) (fun d => quietCorrection (near d)))
    have u := smoothC (n+1) i
    have w := smoothP (n+1) i
    have y := (turnSlope i hi).differentiableAt
    refine ⟨now,?_,?_⟩
    · rw [funext (t.matter n i hi)]
      apply silent.add
      · exact (now.1.byField (by fun_prop)).sub old.1
      · apply silent.scale
        apply silent.byField z
        fun_prop
    · rw [funext (t.cloud n i hi)]
      apply silent.sub
      · exact ((now.2.scale _).sub old.2).sub ((quietLap i now.2 (fun d => (near d).2)).scale _)
      · apply silent.scale
        apply silent.byField z
        fun_prop

end LightDeflection.Matter
