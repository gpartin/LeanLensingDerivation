import LightDeflection.MassScale
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

/- Local infinite-lattice form of the broad release in LeanMetric.Release.
The two input layers may be cut off outside the endpoint stencils. -/
abbrev Shape := CubicSite → ℝ
abbrev Prior := CubicSite → ℝ → ℂ

def flatAt (v : Shape) (i : CubicSite) :=
  v i = 1 ∧ ∀ d, v (nb i d) = 1

def now (v : Shape) (t s : ℝ) : Q :=
  ⟨fun i => ![↑(t*v i),0,↑(Real.sqrt (pop s i))],fun i => ![0,0,↑(rad s i)]⟩

def before (v : Shape) (d : Prior) (t s : ℝ) : Q :=
  ⟨fun i => ![star (d i s) * ↑(t*v i),0,
    star (V2.harmonicPhaseStep (1/19) (load i s)) * ↑(Real.sqrt (pop s i))],
    fun i => ![0,0,star LeanMetric.alpha * ↑(rad s i)]⟩

def probe (v : Shape) (d : Prior) (t s : ℝ) :=
  evolve (1/19) (before v d t s) (now v t s)

theorem freeProbe (v : Shape) (d : Prior) (t s : ℝ) :
    Stage1.FreelyEvolves (1/19) (probe v d t s) := free _ _ _

theorem harmonic (s : ℝ) {i : CubicSite} (h : i ≠ 0) :
    scalarC19Laplacian infiniteGeometry (fun j => (rad s j : ℂ)) i = 0 := by
  have z := c19_slice_kernel_fundamental i
  rw [ite_eq_right h] at z
  have e : scalarC19Laplacian infiniteGeometry (fun j => (rad s j : ℂ)) i =
      (-6*s:ℂ) * ↑(radialLaplacian infiniteGeometry c19SliceKernel i) := by
    unfold scalarC19Laplacian radialLaplacian normalizedWeight
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    unfold rad radius
    push_cast
    ring
  rw [e,z,Complex.ofReal_zero,mul_zero]

theorem lapZero (s t : ℝ) {v : Shape} {i : CubicSite} (h : i ≠ 0) (a : flatAt v i) :
    lap (now v t s).chi i = 0 ∧ lap (W (now v t s)) i = 0 := by
  have z := harmonic s h
  constructor
  · funext k
    fin_cases k
    · simp [lap,now,scalarC19Laplacian]
    · simp [lap,now,scalarC19Laplacian]
    · exact z
  · funext k
    fin_cases k
    · simp [lap,W,now,wedge,scalarC19Laplacian]
    · change _ = (0:ℂ)
      rw [← mul_zero (-(t:ℂ)),← z]
      simp [lap,W,now,wedge,scalarC19Laplacian,Finset.mul_sum,a.1,← show nb = infiniteGeometry.neighbor from rfl,a.2]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro d _
      ring
    · simp [lap,W,now,wedge,scalarC19Laplacian]

def common (t : ℝ) := LeanMetric.alpha - ((H*t^2:ℝ):ℂ)
def phaseOut (d : Prior) (t s : ℝ) (i : CubicSite) :=
  ((2*turn i s-H*t^2:ℝ):ℂ) - star (d i s)

theorem released (d : Prior) (t s : ℝ) {v : Shape} {i : CubicSite} (h : i ≠ 0)
    (a : flatAt v i) (hp : 0 ≤ pop s i) :
    let q := probe v d t s 2
    q.chi i = ![0,0,common t * ↑(rad s i)] ∧
    q.psi i 0 = phaseOut d t s i * (t:ℂ) := by
  obtain ⟨l,z⟩ := lapZero s t h a
  have p : density ((now v t s).psi i) = t^2 + pop s i := by
    simp [density,now,Fin.sum_univ_succ,a.1,Complex.normSq_ofReal,← pow_two,Real.sq_sqrt hp]
  have r : density ((now v t s).chi i) = rad s i ^2 := by
    simp [density,now,Fin.sum_univ_succ,Complex.normSq_ofReal,pow_two]
  have b : pop s i + 3*(rad s i ^2-361)^5/19^8 = K := by
    rw [pop,population,show FlatClock.L c19SliceKernel i = _ from c19_slice_kernel_fundamental i,ite_eq_right h]
    unfold rad w
    ring
  have spin := LeanMetric.reference_rotors.2.2.2.2.2.2.1
  rw [Flyby.Modes.base.2.1] at spin
  intro q
  dsimp only [q,probe,evolve]
  simp only [advance,advanceRow,kickC,kickP,l,z,p,r,add_assoc (t^2),b]
  constructor
  · funext k
    fin_cases k <;> simp [advanceRow,before,now,c3Add,c3ScaleReal,adj,common,H]
    unfold LeanMetric.dt at spin
    push_cast at spin
    change LeanMetric.alpha + starRingEnd ℂ LeanMetric.alpha = _ at spin
    linear_combination -(rad s i:ℂ) * spin
  · simp [before,now,c3Add,c3ScaleReal,adj,a.1,phaseOut,turn,H,load]
    ring
end LightDeflection.Matter
