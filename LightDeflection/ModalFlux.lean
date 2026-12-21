import LightDeflection.LaunchScores
import LightDeflection.OccupiedCount
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Modes
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- One harmonic component of the Stage 14v current before the positive
bond weight. z is the temporal ratio and k the neighbor ratio. -/
def harmonic (z k u : ℂ) :=
  Carrier.flux (star z*u) u (z*u) (star z*(k*u)) (k*u) (z*(k*u))

theorem harmonicFlux (z k u : ℂ) :
    harmonic z k u = 2 * Complex.normSq u * z.im * k.im := by
  unfold harmonic Carrier.flux
  have h (v : ℂ) : Complex.normSq (star z*v) = Complex.normSq (z*v) := by
    simp [map_mul]
  rw [h,h]
  simp [dotR, Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

theorem shiftPositive {L x : ℝ} (h : seen L x) :
    0 < LeanMetric.shift alpha x := by
  obtain ⟨_,U,V,_,_,_,light,_⟩ := h
  by_contra! hn
  have m : alpha.re ≤ (alpha * circle x).re := by
    simp only [Complex.mul_re,circle]
    unfold LeanMetric.shift at hn
    linarith
  apply light _ 1 m one_ne_zero
  rw [(pure_scores alpha beta (circle x) U V _ 0 1 0 reference_rotors.1
    reference_rotors.2.1).1,sub_self,mul_zero]

theorem negativeBranch {L x : ℝ} (h : seen L x) (l : -Real.pi < x) (r : x < 0) :
    (alpha * circle x).im < 0 := by
  have sin : Real.sin x < 0 := by
    have a := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr r) (by linarith)
    rw [Real.sin_neg] at a
    linarith
  have a := shiftPositive h
  unfold LeanMetric.shift at a
  have e := mul_neg_of_pos_of_neg a sin
  have p := mul_nonneg reference_rotors.2.2.2.1.le (sub_nonneg.mpr (Real.cos_le_one x))
  have j : (1 - Real.cos x) * (alpha * circle x).im < 0 := by
    simp only [Complex.mul_im,circle]
    linarith only [e,p,congrArg (fun v : ℝ => alpha.im*v) (Real.sin_sq_add_cos_sq x)]
  exact neg_of_mul_neg_right j (sub_nonneg.mpr (Real.cos_le_one x))

theorem positiveBranch {x : ℝ} (l : 0 < x) (r : x < Real.pi/2) :
    0 < (alpha * circle x).im := by
  obtain ⟨_,_,m,p,_⟩ := reference_rotors
  simp only [Complex.mul_im,circle]
  exact add_pos (mul_pos (by linarith) (Real.sin_pos_of_pos_of_lt_pi l (by linarith)))
    (mul_pos p (Real.cos_pos_of_mem_Ioo ⟨by linarith,r⟩))

/-- Upstream site lies one or two depth units behind this endpoint. -/
def link (x : ℝ) (d : ℤ) (u : ℂ) :=
  harmonic (alpha*circle x) (circle (-(d:ℝ)*(Real.pi/3))) u

theorem oriented (x : ℝ) {d : ℤ} (lo : 1 ≤ d) (hi : d ≤ 2)
    {u : ℂ} (nz : u ≠ 0) :
    (0 < link x d u ↔ (alpha*circle x).im < 0) ∧
    (link x d u < 0 ↔ 0 < (alpha*circle x).im) := by
  have b : (circle (-(d:ℝ)*(Real.pi/3))).im < 0 := by
    have a : (d:ℝ) = 1 ∨ (d:ℝ) = 2 := by exact_mod_cast (show d = 1 ∨ d = 2 by omega)
    change Real.sin _ < 0
    rw [neg_mul,Real.sin_neg]
    apply neg_neg_of_pos
    apply Real.sin_pos_of_pos_of_lt_pi <;> rcases a with g|g <;> rw [g] <;> linarith [Real.pi_pos]
  have p : 0 < 2 * Complex.normSq u := mul_pos (by norm_num) (Complex.normSq_pos.mpr nz)
  rw [link,harmonicFlux]
  constructor
  · exact ⟨fun h => neg_of_mul_neg_right (neg_of_mul_pos_left h b.le) p.le,
      fun h => mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg p h) b⟩
  · exact ⟨fun h => pos_of_mul_pos_right (pos_of_mul_neg_left h b.le) p.le,
      fun h => mul_neg_of_pos_of_neg (mul_pos p h) b⟩

theorem separated {x : ℝ} (h : seen 22 x) :
    (alpha * circle x).re < (circle phase).re := by
  have u := shiftPositive h
  apply lt_trans _ launchBand
  unfold LeanMetric.shift at u
  simp only [Complex.mul_re,circle]
  linarith

theorem planeRatio (i j : CubicSite) :
    profile (Real.pi/3) j =
      circle (-((depth i - depth j : ℤ):ℝ)*(Real.pi/3))*profile (Real.pi/3) i := by
  have e (l : CubicSite) :
      profile (Real.pi/3) l = circle ((depth l:ℝ)*(Real.pi/3)) := by
    have f : LeanDirac.latticePhase (Wave.scale (Real.pi/3) ray) l =
        (depth l:ℝ)*(Real.pi/3) := by
      simp [LeanDirac.latticePhase,Wave.scale,ray,LightDeflection.Dynamic.direction,
        Fin.sum_univ_three,depth]
      ring
    rw [profile,f]
    simp [Wave.carrier,mode,exampleLaunch,Wave.profile,Wave.tangent,circle]
  have mul (x y : ℝ) : circle x * circle y = circle (x+y) := by
    apply Complex.ext <;> simp [circle,Real.cos_add,Real.sin_add]
    ring
  rw [e,e,mul]
  congr 1
  push_cast
  ring

theorem crossing {i : CubicSite} {d : C19Neighbor} {t : ℤ}
    (hi : t ≤ depth i) (hj : depth (nb i d) < t)
    {u : ℂ} (nz : u ≠ 0) :
    ∃ a b c f : ℝ, a < b ∧ b < 0 ∧ 0 < c ∧ c < f ∧
      seen 22 a ∧ seen 22 b ∧ seen 22 c ∧ seen 22 f ∧
      0 < link a (depth i - depth (nb i d)) u ∧
      0 < link b (depth i - depth (nb i d)) u ∧
      link c (depth i - depth (nb i d)) u < 0 ∧
      link f (depth i - depth (nb i d)) u < 0 := by
  obtain ⟨a,b,c,f,l,ab,b0,c0,cf,r,p,q,g,h,_⟩ := complete (L:=22) (by norm_num) (by norm_num)
  have low : 1 ≤ depth i - depth (nb i d) := by omega
  have high : depth i - depth (nb i d) ≤ 2 := by
    rw [stepDepth]
    have w := (LightDeflection.Dynamic.bounds d).1
    omega
  exact ⟨a,b,c,f,ab,b0,c0,cf,p,q,g,h,
    (oriented a low high nz).1.mpr (negativeBranch p l (ab.trans b0)),
    (oriented b low high nz).1.mpr (negativeBranch q (l.trans ab) b0),
    (oriented c low high nz).2.mpr (positiveBranch c0 (cf.trans r)),
    (oriented f low high nz).2.mpr (positiveBranch (c0.trans cf) r)⟩

/-- Every multiplier is a visible phase. All four readouts are initially
nonzero on the actual launch, even though subsequent evolution is forced. -/
theorem allLaunch {z : ℂ} (hz : z ∈ (characteristic 22).roots.toFinset) :
    ∃ x : ℝ, circle x = z ∧ seen 22 x ∧ (alpha*z).re < (circle phase).re ∧
      ∃ U V : ℂ, U ≠ 0 ∧ V ≠ 0 ∧ ∀ j s,
        signal x U V (trace j s) 0 ≠ 0 ∧
        ∀ N, demod x U V (trace j s) N = signal x U V (trace j s) 0 +
          ∑ n ∈ Finset.range N, drive 22 x U V (trace j s) n := by
  obtain ⟨a,b,c,d,_,_,_,_,_,_,p,q,g,h,e⟩ := complete (L:=22) (by norm_num) (by norm_num)
  rw [e] at hz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ⟨a,rfl,p,separated p,launchedScore p⟩
  · exact ⟨b,rfl,q,separated q,launchedScore q⟩
  · exact ⟨c,rfl,g,separated g,launchedScore g⟩
  · exact ⟨d,rfl,h,separated h,launchedScore h⟩

end LightDeflection.Dynamic.Flyby.Modes
