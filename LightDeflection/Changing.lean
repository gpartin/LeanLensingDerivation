import LightDeflection.Polar
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology


def chiLoad (x : Q) (i : CubicSite) :=
  density (x.psi i)+3*(density (x.chi i)-361)^5/(19:ℝ)^8
def psiLoad (x : Q) (i : CubicSite) := density (x.chi i)+density (x.psi i)

def areaChange (x y : Q) (i : CubicSite) (k : Fin 3) :=
  y.chi i 0 * (x.psi i k - y.psi i k) - (x.chi i k - y.chi i k) * y.psi i 0

def changeLink (x y : Q) (i j : CubicSite) :=
  (dotR (W x j 0) (areaChange x y i 1) + dotR (W x j 1) (areaChange x y i 2))/361

def overlapLink (x y : Q) (i j : CubicSite) :=
  dotR (x.chi j 0) (y.chi i 0) +
    (dotR (W x j 0) (W y i 0) + dotR (W x j 1) (W y i 1))/361

private theorem adjPair (p c z : ℂ) (a b : ℂ) :
    dotR (star p*z/361) a + dotR (-star c*z/361) b =
      dotR z (a*p-c*b)/361 := by
  simp [dotR,Complex.mul_re,Complex.mul_im,div_eq_mul_inv]
  ring

private theorem addDot (a b c : ℂ) : dotR (a+b) c = dotR a c + dotR b c := by
  simp [dotR,add_mul]

private theorem changeDot (a b c : ℂ) : dotR a (b+c) = dotR a b + dotR a c := by
  simp [dotR,mul_add]

theorem varyingLink (x y : Q) (i j : CubicSite) :
    linkPair x y i j = overlapLink x y i j + changeLink x y i j := by
  have step (p c z u v : ℂ) :
      dotR (star p*z/361) u + dotR (-star c*z/361) v =
        dotR z (u*p-c*v)/361 := adjPair _ _ _ _ _
  have split (k : Fin 3) :
      y.chi i 0 * x.psi i k - x.chi i k * y.psi i 0 =
      y.chi i 0 * y.psi i k - y.chi i k * y.psi i 0 + areaChange x y i k := by
    unfold areaChange; ring
  have neg (a b c : ℂ) : a - (-b/361 + -c/361) = a+b/361+c/361 := by ring
  have sub (a b : ℂ) : (a-b)/361 = a/361 + -b/361 := by ring
  simp only [linkPair,pullC,pullP,adj_formula,Matrix.cons_val_zero,
    neg_mul,neg,sub,addDot]
  have a := step (x.psi i 1) (x.chi i 1) (W x j 0) (y.chi i 0) (y.psi i 0)
  have b := step (x.psi i 2) (x.chi i 2) (W x j 1) (y.chi i 0) (y.psi i 0)
  rw [split,changeDot] at a b
  simp only [neg_mul] at a b
  unfold overlapLink changeLink
  change _ = dotR (x.chi j 0) (y.chi i 0) +
    (dotR (W x j 0) (y.chi i 0*y.psi i 1-y.chi i 1*y.psi i 0) +
     dotR (W x j 1) (y.chi i 0*y.psi i 2-y.chi i 2*y.psi i 0))/361 + _
  linarith only [a,b]

def vary (x y : Q) (i : CubicSite) :=
  ∑ d : C19Neighbor, c19Weight d *
    ((changeLink x y i (nb i d) + changeLink x y (nb i d) i)/2 - changeLink x y i i)

def pump (x y : Q) (i : CubicSite) :=
  (chiLoad y i - chiLoad x i) * dotR (x.chi i 0) (y.chi i 0) / 2 +
  (psiLoad y i - psiLoad x i) * dotR (x.psi i 0) (y.psi i 0) / 2 +
  (vary x y i - vary y x i)

set_option maxHeartbeats 1200000 in
theorem driftChanges (x y : Q) (i : CubicSite) : drift x y i = pump x y i := by
  have sym (a b : ℂ) : dotR a b = dotR b a := by simp [dotR,Complex.mul_re]; ring
  have swap (j k) : overlapLink y x j k = overlapLink x y k j := by
    unfold overlapLink
    rw [sym (y.chi k 0),sym (W y k 0),sym (W y k 1)]
  have scal (r : ℝ) (a b : ℂ) : dotR ((↑(-r):ℂ)*a) b = -r * dotR a b := by
    simp [dotR,Complex.mul_re,Complex.mul_im]; ring
  rw [driftEq,polarization,polarization,add_sub_add_comm,pump]
  congr 1
  · simp only [onC,onP,scal,chiLoad,psiLoad]
    rw [sym (y.chi i 0),sym (y.psi i 0)]
    ring
  · rw [vary,vary,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    simp only [varyingLink,swap]
    ring

end LightDeflection.Dynamic
