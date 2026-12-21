import LightDeflection.BodySheet
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

/-- Both the value and the first source derivative vanish. -/
def silent (f : ℝ → ℂ) := f 0 = 0 ∧ HasDerivAt f 0 0

theorem silentZero : silent (fun _ => 0) := ⟨rfl,hasDerivAt_const _ _⟩

variable {f g : ℝ → ℂ}

theorem silent.add (a : silent f) (b : silent g) : silent (fun s => f s + g s) :=
  ⟨by simp [a.1,b.1],by simpa using! a.2.add b.2⟩

theorem silent.sub (a : silent f) (b : silent g) : silent (fun s => f s - g s) :=
  ⟨by simp [a.1,b.1],by simpa using! a.2.sub b.2⟩

theorem silent.scale (a : silent f) (k : ℂ) : silent (fun s => k * f s) :=
  ⟨by simp [a.1],by simpa using! a.2.const_mul k⟩

theorem silent.byField (a : silent f) (b : DifferentiableAt ℝ g 0) :
    silent (fun s => g s * f s) :=
  ⟨by simp [a.1],by simpa [a.1] using! b.hasDerivAt.mul a.2⟩

def stencil (f : CubicSite → ℝ → ℂ) (i : CubicSite) (s : ℝ) :=
  scalarC19Laplacian infiniteGeometry (fun j => f j s) i

theorem quietLap {f : CubicSite → ℝ → ℂ} (i : CubicSite)
    (a : silent (f i)) (b : ∀ d, silent (f (nb i d))) : silent (stencil f i) := by
  have t (d : C19Neighbor) := ((a.sub (b d)).scale (c19Weight d))
  constructor
  · unfold stencil scalarC19Laplacian
    apply Finset.sum_eq_zero
    intro d _
    exact (t d).1
  · have e (d : C19Neighbor) (_ : d ∈ Finset.univ) :
        HasDerivAt (fun s => (c19Weight d:ℂ) * (f i s - f (nb i d) s)) 0 0 :=
      (t d).2
    have z := HasDerivAt.fun_sum e
    rw [Finset.sum_const_zero] at z
    exact z

/-- Background fields at tick n measured from the release layer. -/
def axialP (n : ℕ) (i : CubicSite) (s : ℝ) := (history s n).psi i 2
def axialC (n : ℕ) (i : CubicSite) (s : ℝ) := LeanMetric.alpha^n * (rad s i:ℂ)

theorem smoothP (n : ℕ) (i : CubicSite) : DifferentiableAt ℝ (axialP n i) 0 :=
  (orbitSmooth n).2 i 2

theorem smoothC (n : ℕ) (i : CubicSite) : DifferentiableAt ℝ (axialC n i) 0 := by
  unfold axialC rad radius
  fun_prop

end LightDeflection.Matter
