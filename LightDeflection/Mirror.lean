import LightDeflection.Packet
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Reflection about the impact line i₁−i₂ = b. The incoming phase depends
on i₁+i₂. The centered reflection reuses Gravity's exact kernel symmetry. -/
def mirror (b : ℤ) (i : CubicSite) : CubicSite := ![i 0,i 2+b,i 1-b]

theorem twice (b : ℤ) (i : CubicSite) : mirror b (mirror b i) = i := by
  funext k
  fin_cases k <;> simp [mirror]

theorem sameDepth (b : ℤ) (i : CubicSite) : depth (mirror b i) = depth i := by
  simp [depth,mirror]
  ring

def turn : C19Neighbor → C19Neighbor :=
  ![0,1,4,5,2,3,10,11,12,13,6,7,8,9,14,16,15,17]

def flipDir : Equiv.Perm C19Neighbor :=
  ⟨turn,turn,by intro d; fin_cases d <;> rfl,by intro d; fin_cases d <;> rfl⟩

theorem keepWeight (d : C19Neighbor) : c19Weight (flipDir d) = c19Weight d := by
  fin_cases d <;> rfl

theorem mirroredNeighbor (b : ℤ) (i : CubicSite) (d : C19Neighbor) :
    mirror b (nb i d) = nb (mirror b i) (flipDir d) := by
  have e : c19Coord 0 (flipDir d) = c19Coord 0 d ∧
      c19Coord 1 (flipDir d) = c19Coord 2 d ∧ c19Coord 2 (flipDir d) = c19Coord 1 d := by
    revert d; decide
  have step (j : CubicSite) (m : C19Neighbor) (k : Fin 3) :
      nb j m k = j k + c19Coord k m := rfl
  funext k
  fin_cases k <;> simp [mirror,step,e.1,e.2.1,e.2.2] <;> ring

def viewed (b : ℤ) (x : Q) : Q := ⟨x.psi ∘ mirror b,x.chi ∘ mirror b⟩

theorem mirrorLap (b : ℤ) (f : CubicSite → C3) (i : CubicSite) :
    lap (f ∘ mirror b) i = lap f (mirror b i) := by
  funext k
  unfold lap Stage1.InfiniteDynamics.lap scalarC19Laplacian
  apply Fintype.sum_equiv flipDir
  intro d
  simp only [Function.comp_apply,keepWeight,← show nb = infiniteGeometry.neighbor from rfl,
    mirroredNeighbor]

private theorem stateEq {x y : Q} (p : ∀ i, x.psi i = y.psi i)
    (c : ∀ i, x.chi i = y.chi i) : x = y := by
  exact congrArg₂ (fun a b => (⟨a,b⟩:Q)) (funext p) (funext c)

theorem mirrorAdvance (b : ℤ) (x y : Q) :
    advance Wave.tick (viewed b x) (viewed b y) = viewed b (advance Wave.tick x y) := by
  have w : W (viewed b y) = W y ∘ mirror b := rfl
  have hw (i : CubicSite) : lap (W (viewed b y)) i = lap (W y) (mirror b i) := by
    rw [w,mirrorLap]
  have hc (i : CubicSite) : lap (viewed b y).chi i = lap y.chi (mirror b i) := mirrorLap _ _ _
  rw [advance_formula, advance_formula]
  apply stateEq <;> intro i
  · change advanceRow _ _ _ (kickP _ _ (lap (W (viewed b y)) i)) = _
    rw [hw]
    rfl
  · change advanceRow _ _ _ (kickC _ _ (lap (W (viewed b y)) i) (lap (viewed b y).chi i)) = _
    rw [hw,hc]
    rfl

def reflected (b : ℤ) (A : Patch) := A.image (mirror b)

theorem flipMember (b : ℤ) (A : Patch) (i : CubicSite) :
    mirror b i ∈ reflected b A ↔ i ∈ A := by
  rw [reflected,Finset.mem_image]
  constructor
  · rintro ⟨j,hj,e⟩
    rwa [← (Function.Involutive.injective (twice b)) e]
  · exact fun h => ⟨_,h,rfl⟩

theorem samePhase (a : Launch) (e : ℝ) (b : ℤ) (i : CubicSite) (n : ℕ) :
    (beam a e n).chi (mirror b i) = (beam a e n).chi i := by
  have h : LeanDirac.latticePhase (Wave.scale e direction) (mirror b i) =
      LeanDirac.latticePhase (Wave.scale e direction) i := by
    simp [LeanDirac.latticePhase,Wave.scale,direction,mirror,Fin.sum_univ_three]
    ring
  simp only [beam,Wave.history,h]

theorem gravityMirror {b : ℤ} {s : ℝ} (ok : b = 0 ∨ s = 0) (n : ℕ) :
    viewed b (Stage2.history s n) = Stage2.history s n := by
  have r (i : CubicSite) : rad s (mirror b i) = rad s i ∧ pop s (mirror b i) = pop s i := by
    rcases ok with rfl | rfl
    · have m : mirror 0 i = c19SwapSite 1 i := by
        funext k; fin_cases k <;> simp [mirror,c19SwapSite,c19AxisSwap]; rfl
      have h := c19_swap_laplacian 1 c19SliceKernel i
      have f : c19SliceKernel ∘ c19SwapSite 1 = c19SliceKernel := funext (c19_slice_kernel_swap 1)
      rw [f] at h
      simp only [rad,pop,m,c19_slice_kernel_swap,FlatClock.L,← h,and_self]
    · simp [rad,pop,Stage2.population,Stage2.radius]
  apply stateEq <;> intro i <;> simp only [viewed,Function.comp_apply,Stage2.history,Stage2.bodyHistory,
    V37WeakSourceBalance.rotatingLayers]
  · have eq := r i
    unfold rad pop at eq
    rw [eq.1,eq.2]
  · have eq := (r i).1
    unfold rad at eq
    rw [eq]

theorem packetMirror (a : Launch) (e : ℝ) (A : Patch) (c : ℤ)
    {b : ℤ} {s : ℝ} (ok : b = 0 ∨ s = 0) (n : ℕ) :
    packet a e A c s n = viewed b (packet a e (reflected b A) c s n) := by
  have init (m : ℕ) : join c (prepared a e A m) (Stage2.history s m) =
      viewed b (join c (prepared a e (reflected b A) m) (Stage2.history s m)) := by
    have h := gravityMirror ok m
    have hp (i : CubicSite) := congrFun (congrArg (fun x : Q => x.psi) h) i
    have hc (i : CubicSite) := congrFun (congrArg (fun x : Q => x.chi) h) i
    simp only [viewed,Function.comp_apply] at hp hc
    simp only [join,viewed,Function.comp_def,sameDepth,prepared,flipMember,samePhase,hp,hc,vacuum]
  induction n using Nat.twoStepInduction with
  | zero => exact init 0
  | one => exact init 1
  | more m u v =>
    rw [forced (launched a e A c s) m,forced (launched a e (reflected b A) c s) m,
      u,v,mirrorAdvance]

end LightDeflection.Dynamic
