import LightDeflection.BodyMotion
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

/-- An independently specifiable longitudinal change of cloud and a
one-site increment of matter phase charge. The cloud may have a tail. -/
def dent (x : Q) (f : Shape) : Q :=
  ⟨x.psi, fun i => ![0,0,↑(f i)*x.chi i 2]⟩

def seed (x y : Q) (j : CubicSite) (t : ℝ) : Q :=
  ⟨fun i => if i = j then ![0,0,x.psi i 2 - Complex.I*(t:ℂ)*y.psi i 2]
    else x.psi i, x.chi⟩

theorem axialForever {x y : Q} (a : ∀ i, axial x i) (b : ∀ i, axial y i)
    (n : ℕ) (i : CubicSite) : axial (evolve (1/19) x y n) i := by
  induction n using Nat.twoStepInduction generalizing i with
  | zero => exact a i
  | one => exact b i
  | more n u v =>
    rw [forced (free _ _ _) n]
    exact axialStep u v i

theorem frozenCharge {x y : Q} (a : ∀ i, axial x i) (b : ∀ i, axial y i)
    (n : ℕ) (i : CubicSite) :
    let q := evolve (1/19) x y
    charge (q n) (q (n+1)) i = charge x y i := by
  intro q
  induction n with
  | zero => rfl
  | succ n ih =>
    have z (j) : flow (q (n+1)) i j = 0 := by
      rw [flowArea,axialArea (axialForever a b _ i)]
      simp
    rw [← ih,show q (n+2) = _ from forced (free _ x y) n]
    apply sub_eq_zero.mp
    rw [continuity]
    simp [z]

theorem pinnedCharge {s : ℝ} (h : Bath (history s)) (j : CubicSite)
    (f g : Shape) (t : ℝ) (n : ℕ) (i : CubicSite) :
    let x := dent (history s 0) f
    let y := dent (history s 1) g
    excess (evolve (1/19) (seed x y j t) y) (history s) n i =
      if i = j then t*Complex.normSq ((history s 1).psi j 2)/(1/19) else 0 := by
  intro x y
  have a (k) : axial (seed x y j t) k := by
    by_cases e : k = j <;> simp [LightDeflection.Dynamic.axial,seed,x,dent,e,(h.axis 0 k).2.2.1,(h.axis 0 k).2.2.2]
  have b (k) : axial y k := by simp [LightDeflection.Dynamic.axial,y,dent,(h.axis 1 k).2.2.1,(h.axis 1 k).2.2.2]
  have old (m : ℕ) : charge (history s m) (history s (m+1)) i =
      charge (history s 0) (history s 1) i := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← ih,forced h.free m]
      apply sub_eq_zero.mp
      have z (k) : flow (history s (m+1)) i k = 0 := by
        rw [flowArea,axialArea (h.axis _ i)]
        simp
      change charge _ (advance (1/19) _ _) _ - _ = _
      rw [continuity]
      simp [z]
  rw [excess,frozenCharge a b,old]
  by_cases e : i = j
  · subst i
    simp [charge,LeanGauge.Matter.charge,LeanGauge.Matter.cross,asState,seed,x,y,dent,
      Fin.sum_univ_succ,(h.axis 0 j).2.2.1,(h.axis 0 j).2.2.2,Complex.mul_re,Complex.mul_im,
      Complex.normSq_apply]
    ring
  · simp [charge,LeanGauge.Matter.charge,asState,seed,x,y,dent,e]

/-- A nonzero denominator, including on the point-source family. -/
theorem pinnedPositive {s : ℝ} (h : Bath (history s)) (j : CubicSite)
    (f g : Shape) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    let x := dent (history s 0) f
    let y := dent (history s 1) g
    0 < excess (evolve (1/19) (seed x y j t) y) (history s) n j := by
  dsimp only
  rw [pinnedCharge h j f g t n j,ite_eq_left rfl]
  have p := Complex.normSq_pos.mpr (h.present 1 j)
  positivity

end LightDeflection.Matter
