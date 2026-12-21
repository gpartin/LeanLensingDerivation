import LightDeflection.BodyControl
import LightDeflection.BodyObstruction
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

/-- Finite transverse profile on top of the same perturbed axial cloud.
The two real cloud multipliers are independent and need not be compact. -/
def addCore (x : Q) (v : Shape) (z : CubicSite → ℂ) : Q :=
  ⟨fun i => ![z i * ↑(v i),0,x.psi i 2],x.chi⟩

def reference (s : ℝ) (f g : Shape) :=
  evolve (1/19) (dent (history s 0) f) (dent (history s 1) g)

def releaseCore (s : ℝ) (f g v : Shape) (z : CubicSite → ℂ) :=
  evolve (1/19) (addCore (dent (history s 0) f) v (fun i => star (z i)))
    (addCore (dent (history s 1) g) v (fun _ => 1))

variable {s : ℝ} {v : Shape} {A : Patch}

theorem coreDressed (h : Bath (history s)) (f g : Shape) (z : CubicSite → ℂ)
    (hv : ∀ i, i ∉ A → v i = 0) :
    Dressed (releaseCore s f g v z) (reference s f g) A := by
  have a (n : ℕ) (u : Shape) (k : CubicSite) : axial (dent (history s n) u) k := by
    simp [LightDeflection.Dynamic.axial,dent,(h.axis n k).2.2.1,(h.axis n k).2.2.2]
  refine ⟨free _ _ _,free _ _ _,axialForever (a 0 f) (a 1 g),?_⟩
  intro i hi
  have e (n : ℕ) (u : Shape) (w : CubicSite → ℂ) :
      same (addCore (dent (history s n) u) v w) (dent (history s n) u) i := by
    refine ⟨?_,rfl⟩
    funext k
    fin_cases k <;> simp [addCore,dent,hv i hi,(h.axis n i).2.2.1,(h.axis n i).2.2.2]
  exact ⟨e 0 f _,e 1 g _⟩

theorem coreAmount (h : Bath (history s)) (f g v : Shape) (z : CubicSite → ℂ) (A : Patch) :
    amount A (releaseCore s f g v z) (reference s f g) =
      ∑ i ∈ A, (z i).im * v i ^ 2 / (1/19) := by
  apply Finset.sum_congr rfl
  intro i _
  simp [excess,releaseCore,reference,evolve,charge,LeanGauge.Matter.charge,
    LeanGauge.Matter.cross,asState,addCore,dent,Fin.sum_univ_succ,
    (h.axis 0 i).2.2.1,(h.axis 0 i).2.2.2,Complex.mul_im]
  ring

theorem coreTilts (h : Bath (history s)) (f g : Shape) (z : CubicSite → ℂ)
    (hv : ∀ i, i ∉ A → v i = 0) {j : CubicSite} (active : v j ≠ 0) (base : g j ≠ 0) :
    ¬ straight (releaseCore s f g v z 2) := by
  have b := coreDressed h f g z hv
  have tail (k) : Tendsto (fun i => W (releaseCore s f g v z 1) i k) cofinite (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    have out : ∀ᶠ i in cofinite, i ∉ A := by
      apply eventually_cofinite.mpr
      simp
    filter_upwards [out] with i hi
    rw [axialArea (toAxial (b.support i hi).2 (b.aligned 1 i))]
    rfl
  have nz : (history s 1).chi j 2 ≠ 0 := norm_pos_iff.mp (by linarith [(h.radius 1 j).1])
  apply cloudTurns b.body 0 (fun _ => ⟨rfl,rfl⟩) (fun _ => ⟨rfl,rfl⟩)
    (h.present 1) tail (j:=j)
  · exact mul_ne_zero (by exact_mod_cast base) nz
  · left
    simp [releaseCore,evolve,addCore,active]

/-- Subtract the no-source evolution with the same initial transverse
profile and cloud multipliers. This removes acceleration already present
in the control. It does not assume self-binding or a sign. -/
def kickChange (D : Patch) (u : Shape) (q : ℕ → Q) (n : ℕ) :=
  drift D u (q (n+2)) - drift D u (q (n+1))

theorem differentialFall (h : Bath (history s)) (f g : Shape) (z : CubicSite → ℂ)
    (hv : ∀ i, i ∉ A → v i = 0)
    (nz : (∑ i ∈ A, (z i).im * v i ^ 2 / (1/19)) ≠ 0)
    {n : ℕ} {D : Patch} (cover : reach A (n+2) ⊆ D) (u : Shape) :
    let q := fun a => releaseCore a f g v z
    let x := fun a => center u A (q a) (reference a f g)
    accel (x s) n - accel (x 0) n =
      (kickChange D u (q s) n - kickChange D u (q 0) n) /
        ((1/19)*(∑ i ∈ A, (z i).im * v i ^ 2 / (1/19))) := by
  have h0 := environment.self_of_nhds.1
  have step {a : ℝ} (ha : Bath (history a)) :=
    bodyAcceleration (coreDressed ha f g z hv)
      ((coreAmount ha f g v z A).trans_ne nz) cover u
  dsimp only
  rw [step h,step h0,coreAmount h,coreAmount h0,← sub_div]
  rfl

end LightDeflection.Matter
