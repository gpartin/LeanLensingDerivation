import LightDeflection.PeakLoc
import LightDeflection.StandardLimit
import LightDeflection.EchoAudit
import LeanMaxwellDerivation.Sampling
noncomputable section
namespace LightDeflection.EntranceTiming
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic hiding ratio
open LightDeflection.Dynamic.Flyby
open LightDeflection.Dynamic.Flyby.Modes hiding A B
open LightDeflection.PulseSpeed
open LightDeflection.MaxwellReuse
open LightDeflection.PulseComparison
set_option maxHeartbeats 700000

/-- Signed phase quadrature, using the two layers of the actual packet. -/
def turnIm (u v : ℂ) := (u * star v).im
def timeTurn (q : History) (n : ℕ) (i : CubicSite) :=
  turnIm ((q n).chi i 0) ((q (n+1)).chi i 0)
def spaceTurn (q : History) (n : ℕ) (i : CubicSite) :=
  turnIm ((q n).chi i 0) ((q n).chi (back i) 0)

theorem planeTurn (a : Launch) (e : ℝ) (n m : ℕ) (i j : CubicSite) :
    turnIm ((beam a e n).chi i 0) ((beam a e m).chi j 0) =
      a.amp^2 * Real.sin (waveAngle e n i - waveAngle e m j) := by
  change turnIm (Wave.carrier (mode a) (waveAngle e n i) 0)
      (Wave.carrier (mode a) (waveAngle e m j) 0) = _
  simp [turnIm,Wave.carrier,Wave.profile,Wave.tangent,mode,Complex.mul_im,Real.sin_sub]
  ring

/-- Lift a Maxwell observation to the cut launch when the aperture contains
the past cone on the entrance side. This includes layer zero at the cut. -/
theorem patchMatch (a : Launch) (e : ℝ) (F : Patch) (c : ℤ) (s : ℝ)
    (n : ℕ) (D : Patch) (cover : reach D n ⊆ F)
    (left : ∀ j ∈ reach D n, depth j ≤ c) (i : CubicSite) (hi : i ∈ D) :
    let q := packet a e F c s
    same (q n) (beam a e n) i ∧ same (q (n+1)) (beam a e (n+1)) i := by
  induction n generalizing i D with
  | zero =>
    have p := cover hi
    have r := left i hi
    simp [same,packet,cross,evolve,LightDeflection.Dynamic.join,source,prepared,r,p]
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    have t : reach (expand D) n = reach D (n+1) := by
      clear ih cover left
      induction n with
      | zero => rfl
      | succ n u => exact congrArg expand u
    rw [← t] at cover left
    obtain ⟨u,v⟩ := ih _ cover left i (Finset.mem_union_left _ hi)
    refine ⟨v,?_⟩
    rw [forced (launched a e F c s) n, forced (show Stage1.FreelyEvolves Wave.tick (beam a e) from Wave.native_wave (mode a) e) n]
    apply locality _ u v
    intro d
    exact (ih _ cover left (nb i d) (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_image.mpr ⟨d,Finset.mem_univ _,rfl⟩⟩))).2

theorem turns (a : Launch) (e : ℝ) (F : Patch) (c : ℤ) (s : ℝ)
    (n : ℕ) (i : CubicSite) (cover : reach (tandem i) n ⊆ F)
    (left : ∀ j ∈ reach (tandem i) n, depth j ≤ c) :
    let q := packet a e F c s
    timeTurn q n i = a.amp^2 * Real.sin (Wave.phaseStep direction e) ∧
    spaceTurn q n i = a.amp^2 * Real.sin (2*e) := by
  obtain ⟨u,v⟩ := patchMatch a e F c s n _ cover left i (by simp [tandem])
  have w := (patchMatch a e F c s n _ cover left (back i) (by simp [tandem])).1
  dsimp only [timeTurn,spaceTurn]
  rw [u.2,v.2,w.2,planeTurn,planeTurn,back,angleDiff,
    show forward 14 = 2 by norm_num [forward,c19Coord],mul_comm e 2]
  have z : waveAngle e n i - waveAngle e (n+1) i = Wave.phaseStep direction e := by
    unfold waveAngle; push_cast;ring
  rw [z]
  exact ⟨rfl,rfl⟩

/-- Nominal diagonal length √2 per back link, and tick per update, before
any operational clock and ranging conversion. -/
def incidentRate (q : History) (n : ℕ) (i : CubicSite) :=
  Real.sqrt 2 * timeTurn q n i / (Wave.tick * spaceTurn q n i)

def ratioAt (e : ℝ) :=
  Real.sqrt 2 * Real.sin (Wave.phaseStep direction e) / (Wave.tick * Real.sin (2*e))

theorem incidentExact (a : Launch) (e : ℝ) (F : Patch) (c : ℤ) (s : ℝ)
    (n : ℕ) (i : CubicSite) (cover : reach (tandem i) n ⊆ F)
    (left : ∀ j ∈ reach (tandem i) n, depth j ≤ c) :
    incidentRate (packet a e F c s) n i = ratioAt e := by
  obtain ⟨p,q⟩ := turns a e F c s n i cover left
  rw [incidentRate,p,q,ratioAt,mul_left_comm (Real.sqrt 2),mul_left_comm Wave.tick]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 a.lit)

end LightDeflection.EntranceTiming
