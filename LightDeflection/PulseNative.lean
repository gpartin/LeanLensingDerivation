import LightDeflection.SignalPlane
import LightDeflection.Variation
noncomputable section
namespace LightDeflection.PulseSpeed
open LeanMetric LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes

open LeanEinstein.Stage2
set_option maxHeartbeats 1100000

def follows (X : ℝ → Q) (z : Q) :=
  ∀ i, HasDerivAt (fun s => (X s).chi i 0) (z.chi i 0) 0 ∧
       HasDerivAt (fun s => (X s).psi i 0) (z.psi i 0) 0

theorem lapDeriv (f : ℝ → CubicSite → C3) (u : CubicSite → ℂ) (k : Fin 3)
    (du : ∀ i, HasDerivAt (fun s => f s i k) (u i) 0) (i : CubicSite) :
    HasDerivAt (fun s => LightDeflection.Dynamic.lap (f s) i k) (-(LeanMetric.lap grid u i)/2) 0 := by
  have e := HasDerivAt.fun_sum (u:=Finset.univ) (fun d : C19Neighbor =>
    fun _ => ((du i).fun_sub (du (nb i d))).const_mul (c19Weight d:ℂ))
  convert e using 1
  · rfl
  unfold LeanMetric.lap
  rw [show ∀ t : ℂ, -(2*t)/2 = -t by intro t; ring,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro d _
  change -((c19Weight d:ℂ)*(u (nb i d) - u i)) = _
  ring

theorem adjDeriv {f g : ℝ → C3} {w : ℂ}
    (df : ∀ k, DifferentiableAt ℝ (fun s => f s k) 0)
    (dg : DifferentiableAt ℝ (fun s => g s 0) 0)
    (dw : HasDerivAt (fun s => g s 1) w 0)
    (a : f 0 1 = 0) (b : g 0 = 0) :
    HasDerivAt (fun s => adj (f s) (g s) 0) (-star (f 0 2)*w) 0 := by
  have j := (((df 1).hasDerivAt.star.neg.fun_mul dg.hasDerivAt).fun_sub
    ((df 2).hasDerivAt.star.fun_mul dw))
  simpa [adj,a,b] using! j

theorem nativeLinear {X Y : ℝ → Q} {q : History} {n : ℕ}
    (g : regular Y) (base : Y 0 = history 0 (n+1))
    (x : follows X (q n)) (y : follows Y (q (n+1))) (step : ∀ i, tangentAt q n i) :
    follows (fun s => LightDeflection.Dynamic.advance Wave.tick (X s) (Y s)) (q (n+2)) := by
  let r := fun _ : CubicSite => alpha^(n+1)*(radius0:ℂ)
  let p := fun _ : CubicSite => beta^(n+1)*(pop0:ℂ)
  let u := fun i => (q (n+1)).chi i 0
  let v := fun i => (q (n+1)).psi i 0
  have ax (i) : axial (Y 0) i := base.symm ▸ gravityAxial _ _ i
  have R (i) : (Y 0).chi i 2 = r i := by rw [base]; exact (ambient i _).1
  have P' (i) : (Y 0).psi i 2 = p i := by rw [base]; exact (ambient i _).2
  have w (i) : HasDerivAt (fun s => W (Y s) i 1) (area r p u v i) 0 := by
    obtain ⟨a,_,b,_⟩ := ax i
    simpa [W,wedge,a,b,R,P',area,u,v] using!
      (((y i).1.fun_mul (g.2 i 2).hasDerivAt).fun_sub ((g.1 i 2).hasDerivAt.fun_mul (y i).2))
  intro i
  obtain ⟨a,b,c,d⟩ := ax i
  have l := lapDeriv (fun s => W (Y s)) _ 1 w i
  have m := lapDeriv (fun s => (Y s).chi) u 0 (fun j => (y j).1) i
  have z : LightDeflection.Dynamic.lap (W (Y 0)) i = 0 := by
    funext k
    simp [LightDeflection.Dynamic.lap,scalarC19Laplacian,fun j => axialArea (ax j)]
  have e := lapSmooth (x:=fun s => W (Y s)) (areaSmooth g) i 0
  have L := adjDeriv (f:=fun s => (Y s).chi i) (g:=fun s => LightDeflection.Dynamic.lap (W (Y s)) i)
    (g.1 i) e l b z
  have J := adjDeriv (f:=fun s => (Y s).psi i) (g:=fun s => LightDeflection.Dynamic.lap (W (Y s)) i)
    (g.2 i) e l d z
  have C := (densitySmooth (x:=fun s => (Y s).chi i) (g.1 i)).hasDerivAt
  have F := (densitySmooth (x:=fun s => (Y s).psi i) (g.2 i)).hasDerivAt
  have χ := ((((F.fun_add ((((C.sub_const 361).pow 5).const_mul 3).div_const (19^8))).neg).ofReal_comp.fun_mul
    (y i).1).fun_add ((J.const_mul ((2/361:ℝ):ℂ)).fun_add (m.const_mul ((-2:ℝ):ℂ))))
  have ψ := (((C.fun_add F).neg.ofReal_comp.fun_mul (y i).2).fun_add (L.const_mul ((-2/361:ℝ):ℂ)))
  obtain ⟨s,t⟩ := step i
  simp only [LeanMetric.step,LeanMetric.tangent,fields,Matrix.cons_val_zero] at s t
  constructor
  · rw [← s]
    convert ((((y i).1.const_mul 2).fun_sub (x i).1).fun_add (χ.const_mul ((dt:ℂ)^2))) using 1
    · rfl
    simp [a,b,c,d,density,R,P',loadR,radial,Fin.sum_univ_succ,u,v,r,p]
    ring_nf
    simp
  · rw [← t]
    convert ((((y i).2.const_mul 2).fun_sub (x i).2).fun_add (ψ.const_mul ((dt:ℂ)^2))) using 1
    · rfl
    simp [a,b,c,d,density,R,P',loadP,Fin.sum_univ_succ,u,v,r,p]
    ring_nf
    simp

def seedAt (q : History) (n : ℕ) (s : ℝ) : Q :=
  ⟨fun i => ![(s:ℂ)*(q n).psi i 0,0,(history 0 n).psi i 2],
   fun i => ![(s:ℂ)*(q n).chi i 0,0,(history 0 n).chi i 2]⟩

def shot (q : History) (s : ℝ) := evolve Wave.tick (seedAt q 0 s) (seedAt q 1 s)

theorem seedBase (q : History) (n : ℕ) : seedAt q n 0 = history 0 n := by
  have p : (seedAt q n 0).psi = (history 0 n).psi := by
    funext i k
    obtain ⟨_,_,c,d⟩ := gravityAxial 0 n i
    fin_cases k <;> simp [seedAt,c,d]
  have c : (seedAt q n 0).chi = (history 0 n).chi := by
    funext i k
    obtain ⟨a,b,_⟩ := gravityAxial 0 n i
    fin_cases k <;> simp [seedAt,a,b]
  exact congrArg₂ (fun p c => (⟨p,c⟩ : Q)) p c

theorem shotLinear {q : History} (e : ∀ n i, tangentAt q n i) (n : ℕ) :
    shot q 0 n = history 0 n ∧ regular (fun s => shot q s n) ∧
    follows (fun s => shot q s n) (q n) := by
  have st (k : ℕ) : regular (seedAt q k) ∧ follows (seedAt q k) (q k) := by
    constructor
    · constructor <;> intro i j <;> fin_cases j <;> simp [seedAt] <;> fun_prop
    · intro i
      exact ⟨LeanMetric.ray _,LeanMetric.ray _⟩
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨seedBase q 0,st 0⟩
  | one => exact ⟨seedBase q 1,st 1⟩
  | more n u v =>
    refine ⟨?_,nextSmooth u.2.1 v.2.1,nativeLinear v.2.1 v.1 u.2.2 v.2.2 (e n)⟩
    have g := (point_histories.self_of_nhds).1
    change LightDeflection.Dynamic.advance Wave.tick (shot q 0 n) (shot q 0 (n+1)) = _
    rw [forced g n]
    exact congrArg₂ (LightDeflection.Dynamic.advance Wave.tick) u.1 v.1

def mask (F : Patch) (q : History) : History := fun n =>
  ⟨fun i => if i ∈ F then (q n).psi i else 0,
   fun i => if i ∈ F then (q n).chi i else 0⟩

theorem finiteShot (F : Patch) (q : History) (s : ℝ) :
    Stage1.FreelyEvolves Wave.tick (shot (mask F q) s) ∧
    ∀ n i, i ∉ reach F n →
      same (shot (mask F q) s n) (history 0 n) i ∧
      same (shot (mask F q) s (n+1)) (history 0 (n+1)) i := by
  refine ⟨free _ _ _,footprint (free _ _ _) point_histories.self_of_nhds.1 ?_⟩
  intro i hi
  have e (n : ℕ) : same (seedAt (mask F q) n s) (history 0 n) i := by
    have w := seedBase q n
    unfold same
    rw [← w]
    simp [seedAt,mask,hi]
  exact ⟨e 0,e 1⟩

theorem inside (F : Patch) (q : History) (s : ℝ) (n : ℕ) (D : Patch)
    (cover : reach D n ⊆ F) (i : CubicSite) (hi : i ∈ D) :
    same (shot (mask F q) s n) (shot q s n) i ∧
    same (shot (mask F q) s (n+1)) (shot q s (n+1)) i := by
  induction n generalizing D i with
  | zero =>
    have g : i ∈ F := cover hi
    simp [shot,evolve,same,seedAt,mask,g]
  | succ n ih =>
    have a : reach (expand D) n = reach D (n+1) := by
      clear ih cover
      induction n with
      | zero => rfl
      | succ n u => exact congrArg expand u
    have sub : reach (expand D) n ⊆ F := a.symm ▸ cover
    obtain ⟨x,y⟩ := ih _ sub i (Finset.mem_union_left _ hi)
    refine ⟨y,locality Wave.tick x y (fun d => (ih _ sub (nb i d) ?_).2)⟩
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i,hi,Finset.mem_image.mpr ⟨d,Finset.mem_univ _,rfl⟩⟩)

theorem finiteRead {q : History} (e : ∀ n i, tangentAt q n i)
    (D F : Patch) (n : ℕ) (cover : reach D n ⊆ F) (i : CubicSite) (hi : i ∈ D) :
    Tendsto (fun s : ℝ => ‖(shot (mask F q) s n).chi i 0‖ / |s|)
      (𝓝[≠] 0) (𝓝 ‖(q n).chi i 0‖) := by
  obtain ⟨g,_,v⟩ := shotLinear e n
  have h := (hasDerivAt_iff_tendsto_slope_zero.mp (v i).1).norm
  apply h.congr'
  filter_upwards with s
  simp only [zero_add,g,(gravityAxial 0 n i).1,sub_zero,norm_smul,Real.norm_eq_abs,
    abs_inv,div_eq_inv_mul,(inside F q s n D cover i hi).1.2]

end LightDeflection.PulseSpeed
