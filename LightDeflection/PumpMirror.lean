import LightDeflection.PairedChanges
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology


theorem mirrorArm (b : ℤ) (i : CubicSite) : arm b (mirror b i) = -arm b i := by
  simp [arm,mirror,lateral]
  ring

theorem mirrorVary (b : ℤ) (x y : Q) (i : CubicSite) :
    vary (viewed b x) (viewed b y) i = vary x y (mirror b i) := by
  have h (j k) : changeLink (viewed b x) (viewed b y) j k =
      changeLink x y (mirror b j) (mirror b k) := rfl
  unfold vary
  apply Fintype.sum_equiv flipDir
  intro d
  simp only [h,keepWeight,mirroredNeighbor]

theorem mirrorPump (b : ℤ) (x y : Q) (i : CubicSite) :
    pump (viewed b x) (viewed b y) i = pump x y (mirror b i) := by
  rw [pump,pump,mirrorVary,mirrorVary]
  rfl

theorem mirrorChange (b : ℤ) (q : History) (D : Patch) (n : ℕ) :
    changingMoment (fun k => viewed b (q k)) b D n =
      -changingMoment q b (reflected b D) n := by
  rw [changingMoment,changingMoment,reflected,
    Finset.sum_image (Function.Involutive.injective (twice b)).injOn,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mirrorPump,mirrorArm,neg_mul,neg_neg]

theorem changeBaseline (a : Launch) (e : ℝ) (j : CubicSite) {s : ℝ}
    (h : lateral j = 0 ∨ s = 0) (N : ℕ) :
    changeSum (along a e j s) j N = 0 := by
  have v : along a e j s = fun k => viewed (lateral j) (along a e j s k) := by
    funext k
    have t := packetMirror a e (tandem j) (depth j) h k
    rw [tandemSymmetry] at t
    exact t
  unfold changeSum
  apply Finset.sum_eq_zero
  intro n _
  have t := mirrorChange (lateral j) (along a e j s) (screen j) (n+2)
  rw [← v,mirrorScreen] at t
  exact eq_zero_of_neg_eq t.symm

end LightDeflection.Dynamic
