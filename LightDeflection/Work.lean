import LightDeflection.Crossing
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- Coefficients of the cross-site forces. The self term is subtracted
separately. A common 2 times the bond weight is factored out. -/
def pullC (x : Q) (i j : CubicSite) (k : Fin 3) :=
  x.chi j k - adj (x.psi i) (W x j) k / 361
def pullP (x : Q) (i j : CubicSite) (k : Fin 3) :=
  adj (x.chi i) (W x j) k / 361

def onC (x : Q) (i : CubicSite) (k : Fin 3) :=
  ((-(density (x.psi i)+3*(density (x.chi i)-361)^5/19^8):ℝ):ℂ)*x.chi i k
def onP (x : Q) (i : CubicSite) (k : Fin 3) :=
  ((-(density (x.chi i)+density (x.psi i)):ℝ):ℂ)*x.psi i k

def bonds (i : CubicSite) (f : CubicSite → ℂ) :=
  ∑ d : C19Neighbor, (c19Weight d:ℂ)*(f (nb i d)-f i)

theorem adjLap (a : C3) (x : CubicSite → C3) (i : CubicSite) (k : Fin 3) :
    adj a (lap x i) k = -bonds i (fun j => adj a (x j) k) := by
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by revert k; decide
  rcases hk with rfl | rfl | rfl <;>
    simp only [adj_formula, Stage1.InfiniteDynamics.lap, scalarC19Laplacian, bonds, nb,
      Finset.mul_sum,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons,
      ← Finset.sum_add_distrib,← Finset.sum_sub_distrib,← Finset.sum_neg_distrib] <;>
    apply Finset.sum_congr rfl <;> intros <;> ring

theorem decompose (x : Q) (i : CubicSite) (k : Fin 3) :
    kickC (x.psi i) (x.chi i) (lap (W x) i) (lap x.chi i) k =
      onC x i k + 2*bonds i (fun j => pullC x i j k) ∧
    kickP (x.psi i) (x.chi i) (lap (W x) i) k =
      onP x i k + 2*bonds i (fun j => pullP x i j k) := by
  constructor
  · simp only [kickC_formula,c3Add,c3ScaleReal,onC,adjLap,pullC,add_right_inj,bonds,
      Stage1.InfiniteDynamics.lap,scalarC19Laplacian,nb]
    rw [mul_neg,← neg_mul,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    push_cast
    ring
  · simp only [kickP_formula,c3Add,c3ScaleReal,onP,adjLap,pullP,add_right_inj,bonds]
    rw [mul_neg,← neg_mul,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    push_cast
    ring

def dotR (a b : ℂ) : ℝ := (a*star b).re
def kinetic (x y : ℂ) : ℝ := Complex.normSq (y-x)/(2*(1/19:ℝ)^2)

theorem tickWork (a b f : ℂ) :
    let c := 2*b-a+((Wave.tick:ℂ)^2)*f
    kinetic b c - kinetic a b = dotR f (c-a)/2 := by
  change let c := 2*b-a+((((1/19:ℝ):ℂ))^2)*f
         kinetic b c - kinetic a b = dotR f (c-a)/2
  simp [kinetic,dotR,Complex.normSq_apply,Complex.mul_re,Complex.mul_im, sq]
  ring

theorem resolveWork (a d : ℂ) (i : CubicSite) (f : CubicSite → ℂ) :
    dotR (a+2*bonds i f) d/2 = dotR a d/2 +
      ∑ k : C19Neighbor, c19Weight k * (dotR (f (nb i k)) d - dotR (f i) d) := by
  have eq (z : ℂ) : dotR (a+2*z) d/2 = dotR a d/2 + dotR z d := by
    simp [dotR,Complex.mul_re,Complex.mul_im]
    ring
  rw [eq]
  congr 1
  unfold bonds dotR
  rw [Finset.sum_mul,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp [Complex.mul_re,Complex.mul_im]
  ring

end LightDeflection.Dynamic
