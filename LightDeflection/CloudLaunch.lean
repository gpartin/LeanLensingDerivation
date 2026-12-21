import LightDeflection.CloudTrial
import LightDeflection.CloudRotation
import LightDeflection.CloudLag
import LightDeflection.CloudFront
import LightDeflection.BodyCalibration
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

variable (j : CubicSite) (f g : Shape) {t s : ℝ}

theorem trialWedge (h : Bath (history s)) (ht : t ≠ 0) (hg : g j ≠ 0) :
    W (trial j f g t s 1) j ≠ 0 := by
  have nz : (history s 1).chi j 2 ≠ 0 := norm_pos_iff.mp (by linarith [(h.radius 1 j).1])
  intro e
  simpa [W,wedge,trial,evolve,splitNow,dent,nz,ht,hg] using congrFun e 1

theorem oneSiteTurn {q : ℕ → Q} (h : Stage1.FreelyEvolves (1/19) q)
    (mix : pairing (q 1) j ≠ 0) (active : W (q 1) j ≠ 0)
    (tail : ∀ k, Tendsto (fun i => W (q 1) i k) cofinite (𝓝 0))
    (out : ∀ i, i ≠ j → W (q 1) i = 0) : ¬scalarRow q 0 j := by
  obtain ⟨i,_,p,a⟩ := forcedTurn h 0 tail active
  by_cases same : i = j
  · subst i
    exact fun row => mix (a row)
  · rw [(residualPair h 0 i).2,out i same] at p
    simp [pairC] at p

theorem bothTurn (h : Bath (history s)) (ht : t ≠ 0) (hg : g j ≠ 0) :
    let q := trial j f g t s
    ¬straight (q 2) ∧ ¬scalarRow q 0 j := by
  intro q
  have d := splitDressed j f g t h
  have out (i : CubicSite) (hi : i ≠ j) : W (q 1) i = 0 :=
    axialArea (toAxial (d.support i (by simpa using hi)).2 (d.aligned 1 i))
  have tail (k) : Tendsto (fun i => W (q 1) i k) cofinite (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    have z : ∀ᶠ i in cofinite, i ≠ j := by apply eventually_cofinite.mpr; simp
    filter_upwards [z] with i hi
    rw [out i hi]
    rfl
  have nz : (history s 1).chi j 2 ≠ 0 := norm_pos_iff.mp (by linarith [(h.radius 1 j).1])
  have mix : pairing (q 1) j ≠ 0 := by
    simp [q,pairing,trial,evolve,splitNow,dent,pairC,Fin.sum_univ_succ,hg,nz,h.present]
  constructor
  · have filled (i) : (q 1).psi i 2 ≠ 0 := by
      by_cases hi : i = j <;> simp [q,trial,evolve,splitNow,hi,h.present]
    apply cloudTurns d.body 0 (fun _ => ⟨rfl,rfl⟩) (fun _ => ⟨rfl,rfl⟩)
      filled tail (j:=j)
    · exact mul_ne_zero (by exact_mod_cast hg) nz
    · left
      simpa [q,trial,evolve,splitNow] using ht
  · exact oneSiteTurn j d.body mix (trialWedge j f g h ht hg) tail out

theorem trialEdge (h : Bath (history s)) (ht : t ≠ 0) (hg : g j ≠ 0)
    (bound : |g j| ≤ 1)
    (outside : ∀ i, depth j < depth i → f i = 1 ∧ g i = 1) :
    CoreEdge (trial j f g t s) (history s) j := by
  refine ⟨free _ _ _,h,?_,?_⟩
  · intro i hi
    have ne : i ≠ j := by rintro rfl; omega
    have back (n : ℕ) (u : Shape) (a : u i = 1) : (dent (history s n) u).chi i =
        (history s n).chi i := by
      funext k
      fin_cases k <;> simp [dent,a,(h.axis n i).1,(h.axis n i).2.1]
    simp [trial,evolve,splitSeed,splitNow,same,ne,back 0 f (outside i hi).1,back 1 g (outside i hi).2]
  · have nz : (history s 1).chi j 2 ≠ 0 := norm_pos_iff.mp (by linarith [(h.radius 1 j).1])
    constructor
    · right; simp [trial,evolve,splitNow,ht]
    · simp [trial,evolve,splitNow,dent,hg,nz]
    · change ‖(g j:ℂ)*(history s 1).chi j 2‖ ≤ 19
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) bound).trans (by linarith [(h.radius 1 j).2])
    · simpa [trial,evolve,splitNow] using (h.bound 1 j).le

end LightDeflection.Matter
