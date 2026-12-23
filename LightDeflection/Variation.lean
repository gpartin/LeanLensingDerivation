import LightDeflection.Meter
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

open Stage2

def regular (x : ℝ → Q) :=
  (∀ i k, DifferentiableAt ℝ (fun s => (x s).chi i k) 0) ∧
  (∀ i k, DifferentiableAt ℝ (fun s => (x s).psi i k) 0)

theorem orbitSmooth (n : ℕ) : regular (fun s => history s n) := by
  have hr (i) : DifferentiableAt ℝ (fun s => rad s i) 0 := by unfold rad radius; fun_prop
  have hp (i) : DifferentiableAt ℝ (fun s => pop s i) 0 := by
    unfold pop population radius w
    fun_prop (disch := norm_num)
  have pos (i) : 0 < pop 0 i := by simpa [pop,population,radius,K] using background_interior.1
  have band (i) : 0 < V2.centeredPhaseRateSq (1/19) (rad 0 i ^2+pop 0 i) := by
    simpa [rad,pop,population,radius,K] using background_interior.2.2.2
  have pitch (i) : DifferentiableAt ℝ
      (fun s => Real.sqrt (V2.centeredPhaseRateSq (1/19) (rad s i ^2+pop s i))) 0 := by
    have dh : DifferentiableAt ℝ
        (fun s => V2.centeredPhaseRateSq (1/19) (rad s i ^2+pop s i)) 0 := by
      unfold V2.centeredPhaseRateSq
      fun_prop
    exact dh.sqrt (band i).ne'
  constructor
  · intro i k
    change DifferentiableAt ℝ (fun s => V2.clockAmplitude 1 (1/19) K n *
      ((rad s i:ℂ)*haloDirection k)) 0
    fun_prop
  · intro i k
    change DifferentiableAt ℝ (fun s => V2.clockAmplitude (pop s i) (1/19)
      (rad s i ^ 2 + pop s i) n * haloDirection k) 0
    have root := (hp i).sqrt (pos i).ne'
    have unit : DifferentiableAt ℝ
        (fun s => V2.harmonicPhaseStep (1/19) (rad s i ^2 + pop s i)) 0 := by
      simp only [V2.harmonicPhaseStep,Complex.mk_eq_add_mul_I]
      fun_prop
    unfold V2.clockAmplitude
    fun_prop

theorem areaSmooth {x : ℝ → Q} (h : regular x) (i : CubicSite) (k : Fin 3) :
    DifferentiableAt ℝ (fun s => W (x s) i k) 0 := by
  obtain ⟨a,b⟩ := h
  fin_cases k
  · simp only [wedge, Fin.zero_eta, Fin.isValue]
    fun_prop
  · simp only [wedge, Fin.mk_one, Fin.isValue]
    fun_prop
  · simp only [wedge, Fin.reduceFinMk, Fin.isValue]
    fun_prop

theorem adjSmooth {x y : ℝ → C3}
    (a : ∀ k, DifferentiableAt ℝ (fun s => x s k) 0)
    (b : ∀ k, DifferentiableAt ℝ (fun s => y s k) 0) (k : Fin 3) :
    DifferentiableAt ℝ (fun s => adj (x s) (y s) k) 0 := by
  fin_cases k
  · simp only [adj_formula, Fin.isValue, RCLike.star_def, neg_mul, Fin.zero_eta,
    Matrix.cons_val_zero]
    fun_prop
  · simp only [adj_formula, Fin.isValue, RCLike.star_def, neg_mul, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    fun_prop
  · simp only [adj_formula, Fin.isValue, RCLike.star_def, neg_mul, Fin.reduceFinMk, Matrix.cons_val]
    fun_prop

theorem lapSmooth {x : ℝ → CubicSite → C3}
    (a : ∀ i k, DifferentiableAt ℝ (fun s => x s i k) 0) (i : CubicSite) (k : Fin 3) :
    DifferentiableAt ℝ (fun s => lap (x s) i k) 0 := by
  unfold lap Stage1.InfiniteDynamics.lap scalarC19Laplacian
  fun_prop

theorem densitySmooth {x : ℝ → C3}
    (h : ∀ k, DifferentiableAt ℝ (fun s => x s k) 0) :
    DifferentiableAt ℝ (fun s => density (x s)) 0 := by
  simp only [density,Complex.normSq_apply]
  fun_prop

set_option maxHeartbeats 600000 in
theorem nextSmooth {x y : ℝ → Q} (h : regular x) (g : regular y) :
    regular (fun s => advance Wave.tick (x s) (y s)) := by
  have w := lapSmooth (x:=fun s => W (y s)) (areaSmooth g)
  have l := lapSmooth (x:=fun s => (y s).chi) g.1
  obtain ⟨ac,ap⟩ := h
  obtain ⟨bc,bp⟩ := g
  constructor <;> intro i k
  all_goals
    have c := densitySmooth (x:=fun s => (y s).chi i) (bc i)
    have p := densitySmooth (x:=fun s => (y s).psi i) (bp i)
  · have z := adjSmooth (x:=fun s => (y s).psi i) (y:=fun s => lap (W (y s)) i) (bp i) (w i) k
    simp only [advance_formula,advanceRow_formula,kickC_formula,c3Add,c3ScaleReal]
    fun_prop
  · have z := adjSmooth (x:=fun s => (y s).chi i) (y:=fun s => lap (W (y s)) i) (bc i) (w i) k
    simp only [advance_formula,advanceRow_formula,kickP_formula,c3Add,c3ScaleReal]
    fun_prop

theorem packetSmooth (a : Launch) (e : ℝ) (A : Patch) (c : ℤ) (n : ℕ) :
    regular (fun s => packet a e A c s n) := by
  have init (m : ℕ) : regular (fun s => join c (source a e A m) (history s m)) := by
    obtain ⟨u,v⟩ := orbitSmooth m
    constructor <;> intro i k <;> by_cases h : depth i ≤ c <;> simp [join,h] <;> first | exact u i k | exact v i k
  induction n using Nat.twoStepInduction with
  | zero => exact init 0
  | one => exact init 1
  | more n u v => exact nextSmooth (x:=fun s => packet a e A c s n) (y:=fun s => packet a e A c s (n+1)) u v

theorem feedSmooth {q : ℝ → History} (h : ∀ n, regular (fun s => q s n))
    (n : ℕ) (k : Fin 3) (i j : CubicSite) :
    DifferentiableAt ℝ (fun s => feed (q s) n k i j) 0 := by
  have w := areaSmooth (x:=fun s => q s (n+1)) (h (n+1)) j
  have p := adjSmooth (x:=fun s => (q s (n+1)).psi i) (y:=fun s => W (q s (n+1)) j)
    ((h (n+1)).2 i) w k
  have c := adjSmooth (x:=fun s => (q s (n+1)).chi i) (y:=fun s => W (q s (n+1)) j)
    ((h (n+1)).1 i) w k
  have u (m : ℕ) := (h m).1
  have v (m : ℕ) := (h m).2
  unfold feed dotR pullC pullP dc dp
  simp [Complex.mul_re]
  fun_prop

theorem windowSmooth (a : Launch) (e : ℝ) (A : Patch) (c : ℤ)
    (D : Patch) (N : ℕ) (k : Fin 3) (axis : C19Neighbor → ℝ) :
    DifferentiableAt ℝ (fun s => window (packet a e A c s) D N k axis) 0 := by
  have hf := feedSmooth (q:=packet a e A c) (packetSmooth a e A c)
  unfold window reading current
  fun_prop

theorem contrastSmooth (a : Launch) (e : ℝ) (A : Patch) (c : ℤ)
    (D : Patch) (N : ℕ) (k : Fin 3) (axis : C19Neighbor → ℝ) :
    DifferentiableAt ℝ (fun s => contrast a e A c s D N k axis) 0 :=
  (windowSmooth a e A c D N k axis).sub (windowSmooth a e ∅ c D N k axis)

end LightDeflection.Dynamic
