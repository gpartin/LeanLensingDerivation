import LightDeflection.ClockReading
import LightDeflection.Orientation
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

/-- Scale 1/n. D is a fixed number of update blocks decided before launch.
The flat aperture has a guard band for both stations through D*n updates. -/
def aperture (D n : ℕ) : Patch :=
  Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(((D+3)*n:ℕ):ℤ)) (((D+3)*n:ℕ):ℤ))

theorem inBox (D n : ℕ) (i : CubicSite) :
    i ∈ aperture D n ↔ ∀ k : Fin 3, |i k| ≤ ((D:ℤ)+3)*n := by
  simp [aperture,Fintype.mem_piFinset,abs_le]

def testShot (D n : ℕ) : Shot :=
  ⟨exampleLaunch,pitchStep n,aperture D n,0,by
    apply (inBox _ _ _).mpr
    intro k
    simp only [Pi.zero_apply,abs_zero]
    positivity⟩

theorem onAxis (m : ℕ) : nose 0 m = ![0,(m:ℤ),(m:ℤ)] := by
  induction m with
  | zero => funext k; fin_cases k <;> rfl
  | succ m h =>
    rw [nextNose,h,lead]
    funext k
    rw [stepAt]
    fin_cases k <;> norm_num [c19Coord]

theorem scaledInterval (D n : ℕ) (hn : 0 < n) :
    pitchStep n * (n:ℝ) = 1 ∧
    pitchStep n * ((D*n:ℕ):ℝ) * Wave.tick = (D:ℝ)/19 ∧
    pitchStep n * ((depth ((testShot D n).station (2*n)):ℝ) -
      depth ((testShot D n).station n)) = 2 := by
  have ne : (n:ℝ) ≠ 0 := by positivity
  rw [Shot.rangeLaw,Shot.rangeLaw]
  change (n:ℝ)⁻¹ * _ = _ ∧ (n:ℝ)⁻¹ * _ * (1/19) = _ ∧ (n:ℝ)⁻¹ * _ = _
  push_cast
  field_simp
  ring_nf
  simp

theorem unlit (D n m : ℕ) {s : ℝ} (h : Bath (Stage2.history s)) (k : ℕ) (hk : k < m) :
    let p := testShot D n
    level p (p.station m) s k = 0 := by
  intro p
  have a := packetCone p.a p.e p.F (depth p.j) h k (p.station m) (by rw [p.rangeLaw]; omega)
  rw [level,size,a.1,a.2.2.1,norm_zero,zero_add]


end LightDeflection.Receiver
