import LightDeflection.SiteForces
noncomputable section
namespace LightDeflection.Dynamic.Links.Collective
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

private theorem rowAlgebra (x y a b f g z t u v p r m k : ℂ) (α β μ w : ℝ) :
    let l := (Wave.tick:ℂ)^2*f + 2*(α:ℂ)*(x-a) + (μ:ℂ)*x
    let h := (Wave.tick:ℂ)^2*g + 2*(α:ℂ)*(y-b) + (μ:ℂ)*y
    w*(dotR (y+(β:ℂ)*z) l - dotR (x+(β:ℂ)*t) h)/2 +
      w*(dotR z (u-(β:ℂ)*l) - dotR t (v-(β:ℂ)*h))/2 +
      w*(dotR p m - dotR r k)/2 =
    w*(dotR y f - dotR x g)/722 +
      w*((dotR z u + dotR p m)-(dotR t v + dotR r k))/2 +
      2*α*(w*(dotR b x - dotR a y)/2) := by
  intro l h
  have mix (x z l u : ℂ) :
      dotR (x+(β:ℂ)*z) l + dotR z (u-(β:ℂ)*l) = dotR x l + dotR z u := by
    simp [dotR,Complex.mul_re,Complex.mul_im]; ring
  have det : dotR y l - dotR x h = (dotR y f - dotR x g)/361 +
      2*α*(dotR b x - dotR a y) := by
    unfold l h
    rw [show Wave.tick = 1/19 by rfl]
    simp [dotR,Complex.mul_re,Complex.mul_im,div_eq_mul_inv,sq]
    ring
  linear_combination w/2 * (mix y z l u) - w/2 * (mix x t h v) + w/2 * det

theorem onLink (q : History) (n : ℕ) (α β μ : ℝ) (i : CubicSite) (d : C19Neighbor) :
    (∑ c, fluxOf (rows (q (n+1)) β c) (motionRows (q n) (q (n+1)) α β μ c) i d) =
    drive (q (n+1)) i d + areaNow (q n) (q (n+1)) i d + 2*α*halfLink q n i d := by
  rw [Fin.sum_univ_three]
  let x := q (n+1)
  let l := nb i d
  exact rowAlgebra (x.chi i 0) (x.chi l 0) ((q n).chi i 0) ((q n).chi l 0)
    (Screen.push .chi x i 0) (Screen.push .chi x l 0)
    (-adj (x.psi i) (W x l) 0 / 361) (-adj (x.psi l) (W x i) 0 / 361)
    (moveAt .chi (q n) x i) (moveAt .chi (q n) x l)
    (pullP x i l 0) (pullP x l i 0) (moveAt .psi (q n) x i) (moveAt .psi (q n) x l)
    α β μ (c19Weight d)

theorem pooled (q : History) (j : CubicSite) (n : ℕ) (α β μ : ℝ) :
    joint (screen j) (q (n+2)) (q (n+3)) α β μ =
      impulseAt q j n + mixedAt q j n + 2*α*directAt q j n := by
  rw [unpack,show n+3 = n+2+1 by rfl]
  simp only [onLink,project,mul_add,Finset.sum_add_distrib,Finset.mul_sum,
    impulseAt,mixedAt,directAt,halfScreen,halfRead,mul_left_comm (sideways _) (2*α)]

private theorem stepView (a x : Q) (b : ℤ) (α β μ : ℝ) (c : Fin 3) (i : CubicSite) :
    motionRows (viewed b a) (viewed b x) α β μ c i =
      motionRows a x α β μ c (mirror b i) := by
  have w : W (viewed b x) = W x ∘ mirror b := rfl
  have hc : lap (viewed b x).chi i = lap x.chi (mirror b i) := mirrorLap _ _ _
  simp only [motionRows,moveAt,Screen.push,w,mirrorLap,hc]
  rfl

theorem jointFlip (a x : Q) (j : CubicSite) (α β μ : ℝ) :
    joint (screen j) (viewed (lateral j) a) (viewed (lateral j) x) α β μ =
    -joint (screen j) a x α β μ := by
  rw [unpack,unpack]
  unfold project
  conv_rhs => rw [← mirrorScreen j,reflected,Finset.sum_image
    (Function.Involutive.injective (twice (lateral j))).injOn,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_neg_distrib]
  apply Fintype.sum_equiv flipDir
  intro d
  simp only [sideFlip,neg_mul,neg_neg,fluxOf,keepWeight,stepView,← mirroredNeighbor]
  rfl

end LightDeflection.Dynamic.Links.Collective
