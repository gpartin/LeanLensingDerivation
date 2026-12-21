import LightDeflection.CoreOnset
noncomputable section
namespace LightDeflection.CoreSplit
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Matter
open LightDeflection.MetricTransfer LightDeflection.MixedOnset
open scoped LeanEinstein.Stage2
open LightDeflection.CoreOnset
set_option maxHeartbeats 500000


/-- In-plane does not assume an axial regulator. Its transverse
component has already been generated at layer two. -/
def plane (x : Q) : Prop := ∀ i, x.psi i 1 = 0 ∧ x.chi i 1 = 0

theorem planar {x y : Q} (a : plane x) (b : plane y) : plane (advance (1/19) x y) := by
  intro i
  have l : lap y.chi i 1 = 0 := by
    have h (j) := (b j).2
    simp [lap,scalarC19Laplacian,h]
  have g (k : Fin 3) (hk : k ≠ 1) : lap (W y) i k = 0 := by
    have e (j) : W y j k = 0 := by
      fin_cases k <;> simp [W,wedge,(b j).1,(b j).2] at hk ⊢
    simp [lap,scalarC19Laplacian,e]
  simp [advance,advanceRow,kickP,kickC,c3Add,c3ScaleReal,adj,
    g 0 (by decide),g 2 (by decide),l,(a i).1,(a i).2,(b i).1,(b i).2]

theorem packetPlane {w : History} (p : polar (w 0)) (q : polar (w 1))
    (A : Patch) (s : ℝ) (n : ℕ) : plane (MixedOnset.packet A w s n) := by
  obtain ⟨a,b⟩ := shapes p q A s
  induction n using Nat.twoStepInduction with
  | zero => exact fun i => ⟨(a i).1,(a i).2.2⟩
  | one => exact fun i => ⟨(b i).1,(b i).2.2⟩
  | more n u v => exact planar u v

/-- Direct substitution for layer three at any site. All components of
the regulator, including the new one, contribute to the well. -/
theorem fields (x y : Q) (b : plane y) (i : CubicSite) :
    let v := y.psi i 0
    let a := y.psi i 2
    let z := y.chi i 0
    let h := y.chi i 2
    let g := lap (W y) i 1
    let k := (↑(density (y.psi i) + Stage2.w (density (y.chi i))) : ℂ)
    let t := (↑(density (y.psi i) + density (y.chi i)) : ℂ)
    let r := advance (1/19) x y
    r.psi i 0 = 2*v - x.psi i 0 + (-t*v + 2*star h*g/361)/361 ∧
    r.chi i 0 = 2*z - x.chi i 0 + (-k*z - 2*star a*g/361 - 2*lap y.chi i 0)/361 ∧
    r.chi i 2 = 2*h - x.chi i 2 + (-k*h + 2*star v*g/361 - 2*lap y.chi i 2)/361 := by
  simp [advance,advanceRow,kickP,kickC,adj,c3Add,c3ScaleReal,(b i).1,(b i).2,Stage2.w]
  refine ⟨?_,?_,?_⟩ <;> ring

/-- n counts updates after the launch pair. n = 1 is CoreOnset. -/
def readAt (A : Patch) (w : History) (n : ℕ) (m : Bool) (s : ℝ) (i : CubicSite) :=
  if m then Complex.normSq ((MixedOnset.packet A w s (n+1)).psi i 0)
  else density ((history s (n+1)).chi i) -
       density ((MixedOnset.packet A w s (n+1)).chi i)

variable {A : Patch} {w : History} {i : CubicSite} {n : ℕ}

theorem onset (A : Patch) (w : History) (m : Bool) :
    readAt A w 1 m = marker A w m := rfl

theorem regularAt (A : Patch) (w : History) (n : ℕ) (m : Bool) (i : CubicSite) :
    DifferentiableAt ℝ (fun s => readAt A w n m s i) 0 := by
  obtain ⟨hc,hp⟩ := launchRegular A w (n+1)
  cases m
  · exact (densitySmooth (x:=fun s => (history s (n+1)).chi i)
      ((orbitSmooth (n+1)).1 i)).sub
      (densitySmooth (x:=fun s => (MixedOnset.packet A w s (n+1)).chi i) (hc i))
  · have d := hp i 0
    simp only [readAt,ite_true,Complex.normSq_apply]
    fun_prop

theorem outside (m : Bool) {s : ℝ} (h : Bath (history s))
    (hi : i ∉ reach A n) : readAt A w n m s i = 0 := by
  have b := valid A w h
  obtain ⟨u,v⟩ := (footprint b.body b.background b.support n i hi).2
  have a := (gravityAxial s (n+1) i).2.2.1
  cases m <;> simp [readAt,u,v,a]

attribute [local irreducible] readAt

def highest (f : Shape) (j : CubicSite) := ∀ i, f i ≤ f j

/-- A finite control gap confines *every* maximizing site to the
claimed region even in the presence of symmetry ties inside it. -/
theorem confined (m : Bool) (R : CubicSite → Prop) (j : CubicSite)
    (pos : 0 < readAt A w n m 0 j)
    (gap : ∀ i ∈ reach A n, ¬ R i → readAt A w n m 0 i < readAt A w n m 0 j) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ i, highest (readAt A w n m s) i → R i := by
  have d (k) := (regularAt A w n m k).continuousAt
  have all : ∀ᶠ s : ℝ in 𝓝 0, ∀ i ∈ reach A n, ¬ R i →
      readAt A w n m s i < readAt A w n m s j := by
    apply (eventually_all_finset _).mpr
    intro i hi
    by_cases r : R i
    · exact Eventually.of_forall fun _ h => (h r).elim
    filter_upwards [(d i).eventually_lt (d j) (gap i hi r)] with s hs _
    exact hs
  filter_upwards [all,environment,(d j).eventually (lt_mem_nhds pos)] with s hs h hp i best
  by_contra nr
  apply not_lt_of_ge (best j)
  by_cases hi : i ∈ reach A n
  · exact hs i hi nr
  rw [outside m h.1 hi]
  exact hp

/-- The absence of a common maximum is robust. A local witness above
the matter site suffices. No distant boundary maximum is needed. -/
theorem separate (j k : CubicSite) (pos : 0 < readAt A w n true 0 j)
    (gap : ∀ i ∈ reach A n, i ≠ j → readAt A w n true 0 i < readAt A w n true 0 j)
    (rise : readAt A w n false 0 j < readAt A w n false 0 k) :
    ∀ᶠ s : ℝ in 𝓝 0, ¬ ∃ i, highest (readAt A w n true s) i ∧
      highest (readAt A w n false s) i := by
  have d (i) := (regularAt A w n false i).continuousAt
  filter_upwards [confined true (· = j) j pos gap,(d j).eventually_lt (d k) rise] with s h r
  rintro ⟨i,a,b⟩
  obtain rfl := h i a
  exact not_lt_of_ge (b k) r

/-- A jointly peaked start followed by separation cannot be part of
any longer common-peak trajectory, regardless of the allowed speed. -/
theorem breaks (j k : CubicSite) (pos : 0 < readAt A w 2 true 0 j)
    (gap : ∀ i ∈ reach A 2, i ≠ j → readAt A w 2 true 0 i < readAt A w 2 true 0 j)
    (rise : readAt A w 2 false 0 j < readAt A w 2 false 0 k) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ N : ℕ, 2 ≤ N → ¬ ∃ path : ℕ → CubicSite,
      ∀ t, 1 ≤ t → t ≤ N → ∀ m, highest (readAt A w t m s) (path t) := by
  filter_upwards [separate (A:=A) (w:=w) (n:=2) j k pos gap rise] with s hs N hN
  rintro ⟨path,H⟩
  exact hs ⟨path 2,H 2 (by decide) hN true,H 2 (by decide) hN false⟩

def numerator (A : Patch) (w : History) (n : ℕ) (m : Bool) (b : ℤ) (s : ℝ) :=
  CoreOnset.moment (reach A n) (readAt A w n m s) b

def mass (A : Patch) (w : History) (n : ℕ) (m : Bool) (s : ℝ) :=
  ∑ i ∈ reach A n, readAt A w n m s i

def location (A : Patch) (w : History) (n : ℕ) (m : Bool) (b : ℤ) (s : ℝ) :=
  numerator A w n m b s / mass A w n m s

theorem derivative (m : Bool) (b : ℤ)
    (pos : 0 < mass A w n m 0) (z : numerator A w n m b 0 = 0) :
    HasDerivAt (location A w n m b)
      (deriv (numerator A w n m b) 0 / mass A w n m 0) 0 := by
  have den : DifferentiableAt ℝ (mass A w n m) 0 :=
    (HasDerivAt.fun_sum (fun i _ => (regularAt A w n m i).hasDerivAt)).differentiableAt
  have num : DifferentiableAt ℝ (numerator A w n m b) 0 := by
    unfold numerator CoreOnset.moment
    exact (HasDerivAt.fun_sum (fun i _ =>
      ((regularAt A w n m i).hasDerivAt.const_mul (((b:ℝ) - lateral i) / 2)))).differentiableAt
  have d := num.hasDerivAt.div den.hasDerivAt pos.ne'
  rw [z,zero_mul,sub_zero,sq,mul_div_mul_right _ _ pos.ne'] at d
  exact d

/-- The two normalized centers go to opposite sides of their common
control axis for one and the same positive source. -/
theorem opposite (b : ℤ) (pos : ∀ m, 0 < mass A w n m 0)
    (z : ∀ m, numerator A w n m b 0 = 0)
    (u : 0 < deriv (numerator A w n true b) 0)
    (v : deriv (numerator A w n false b) 0 < 0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < location A w n true b s ∧ location A w n false b s < 0 := by
  have a := decrease (derivative true b (pos true) (z true)).neg
    (neg_neg_of_pos (div_pos u (pos true)))
  have d := decrease (derivative false b (pos false) (z false))
    (div_neg_of_neg_of_pos v (pos false))
  filter_upwards [a,d] with s hs ht
  simp only [Pi.neg_apply,neg_lt_neg_iff,location,z,zero_div] at hs ht
  exact ⟨hs,ht⟩

/-- The matter moment actually crosses the axis between the first two
readings. A persistent outward sign is impossible on this interval. -/
theorem reversal (b : ℤ) (pos : ∀ m, 0 < mass A w 2 m 0)
    (z : ∀ m, numerator A w 2 m b 0 = 0)
    (u : 0 < deriv (numerator A w 2 true b) 0)
    (v : deriv (numerator A w 2 false b) 0 < 0)
    (p : 0 < mass A w 1 true 0) (q : numerator A w 1 true b 0 = 0)
    (r : deriv (numerator A w 1 true b) 0 < 0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, location A w 1 true b s < 0 ∧
      0 < location A w 2 true b s ∧ location A w 2 false b s < 0 := by
  have first : ∀ᶠ s : ℝ in 𝓝[>] 0, location A w 1 true b s < location A w 1 true b 0 := by
    unfold mass at p
    unfold numerator at q r
    unfold location numerator mass
    simp only [onset,reach] at p q r ⊢
    exact CoreOnset.centerOut (A:=A) (w:=w) true b p q r
  filter_upwards [opposite (A:=A) (w:=w) (n:=2) b pos z u v,first] with s h e
  have zero : location A w 1 true b 0 = 0 := by rw [location,q,zero_div]
  rw [zero] at e
  exact ⟨e,h⟩

/-- A lower certificate on the absolute kernel, without antisymmetrizing.
Use only the common point kernel, independent of the vacuum example. -/
theorem gain (E : Patch) (off : ∀ j ∈ E, j ≠ 0) (c t : Shape)
    (lower : ∀ j ∈ E, 0 ≤ c j) (strict : ∃ j ∈ E, 0 < c j) {v : ℝ}
    (bound : ∑ j ∈ E, (c j * c19SliceKernel j +
      t j * radialLaplacian infiniteGeometry c19SliceKernel j) ≤ v) : 0 < v := by
  have z (j) (h : j ∈ E) : radialLaplacian infiniteGeometry c19SliceKernel j = 0 := by
    have e : radialLaplacian infiniteGeometry c19SliceKernel j = EmptyFar.source j :=
      c19_slice_kernel_fundamental j
    simp [e,EmptyFar.source,off j h]
  apply lt_of_lt_of_le _ bound
  apply Finset.sum_pos'
  · intro j hj
    rw [z j hj,mul_zero,add_zero]
    exact mul_nonneg (lower j hj) (EmptyFar.kernelPositive j).le
  · obtain ⟨j,hj,h⟩ := strict
    refine ⟨j,hj,?_⟩
    rw [z j hj,mul_zero,add_zero]
    exact mul_pos h (EmptyFar.kernelPositive j)

/-- If a sample exceeds the original maximum, no shift or other
relabeling of the unchanged lattice profile can reproduce it. -/
theorem reshaped (j : CubicSite) (peak : highest (readAt A w n true 0) j)
    (rise : 0 < deriv (fun s => readAt A w n true s j) 0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, readAt A w n true 0 j < readAt A w n true s j ∧
      ¬ ∃ relabel : CubicSite → CubicSite, ∀ i, readAt A w n true s i =
        readAt A w n true 0 (relabel i) := by
  have d := (regularAt A w n true j).hasDerivAt
  filter_upwards [decrease d.neg (neg_neg_of_pos rise)] with s h
  have lt : readAt A w n true 0 j < readAt A w n true s j := neg_lt_neg_iff.mp h
  refine ⟨lt,?_⟩
  rintro ⟨f,hf⟩
  rw [hf j] at lt
  exact not_lt_of_ge (peak (f j)) lt

end LightDeflection.CoreSplit
