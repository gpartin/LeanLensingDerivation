import LightDeflection.Margin
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

open Stage2

/-- Direct chi work belonging to the time pair (n,n+1).
The centered displacement uses this half twice, on successive ticks. -/
def halfLink (q : History) (n : ℕ) (i : CubicSite) (d : C19Neighbor) :=
  c19Weight d * (dotR ((q n).chi (nb i d) 0) ((q (n+1)).chi i 0) -
                 dotR ((q n).chi i 0) ((q (n+1)).chi (nb i d) 0)) / 2

def carryCore (i m h : CubicSite) (s : ℝ) :=
  2 + (overlap i m s + overlap i h s)/361
def carrySlope (i m h : CubicSite) :=
  ((P1 i+P1 m)/2 + (P1 i+P1 h)/2)/361
def through (j : CubicSite) (d : C19Neighbor) :=
  carryCore (endSite j d) (lead j) (nb j d)
def throughSlope (j : CubicSite) (d : C19Neighbor) :=
  carrySlope (endSite j d) (lead j) (nb j d)

theorem throughDerivative {j : CubicSite} (hj : 2 ≤ lateral j)
    {d : C19Neighbor} (hd : rise d = 1) :
    HasDerivAt (through j d) (throughSlope j d) 0 := by
  have k : -1 ≤ skew d := (show ∀ t, rise t = 1 → -1 ≤ skew t by decide) d hd
  have n (i : CubicSite) (h : 0 < lateral i) : i ≠ 0 := by
    rintro rfl
    exact (lt_irrefl (0:ℤ)) h
  have a := n (endSite j d) (by rw [endSite,lateralStep,leadSide]; omega)
  have b := n (lead j) (by rw [leadSide]; omega)
  have c := n (nb j d) (by rw [lateralStep]; omega)
  exact (((overlapRate _ _ a b).add (overlapRate _ _ a c)).div_const 361).const_add 2

theorem throughOrder {j : CubicSite} (hj : 2 ≤ lateral j)
    {d : C19Neighbor} (hd : rise d = 1) (ho : skew d = 1) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < through j d s ∧ through j d s < through j (flipDir d) s := by
  have z (v) : through j v 0 = 2+(bath+bath)/361 := by
    simp only [through,carryCore,overlapZero]
  have p : 0 < 2+(bath+bath)/361 := by have := background_interior.1; positivity
  refine compareRight (throughDerivative hj hd) (throughDerivative hj ((flipFacts d).1.trans hd))
    (z d) (z _) p ?_
  have pos : 0 < 2*χref*Stage2.slope := by norm_num [Stage2.slope,w]
  have one := mul_lt_mul_of_pos_left (pairOrder j _ rfl (by omega) ho) pos
  have two := mul_lt_mul_of_pos_left (pairOrder (lead j) _ (leadSide j) (by omega) ho) pos
  unfold throughSlope carrySlope P1 endSite
  linarith only [one,two]

private theorem linkValue (w : ℝ) (A p u v : ℂ) :
    w * dotR A (gain*((w:ℂ)*(A*yc p u)+(w:ℂ)*A*yc p v))/2 =
      factor w A * (2 + (dotR p u + dotR p v)/361) := by
  rw [show (w:ℂ)*(A*yc p u)+(w:ℂ)*A*yc p v = (A*1)*((w:ℂ)*(yc p u+yc p v)) by ring]
  simp only [mul_one]
  have r (z : ℂ) : dotR A (gain*(A*z)) = (2/361)*Complex.normSq A*dotR 1 z := by
    simpa only [mul_one] using scaleDot A 1 z
  rw [r]
  simp [dotR,Complex.mul_re,Complex.mul_im,yc,factor,div_eq_mul_inv]
  ring

theorem firstCarry {q : History} {j : CubicSite} {s : ℝ} {u : ℂ} {d : C19Neighbor}
    (t : Starting q j s u) (hb : Bath (history s)) (hd : rise d = 1) :
    halfLink q 2 (endSite j d) (c19Reverse d) = factor (c19Weight d) (gain*u)*through j d s := by
  let i := endSite j d
  have now := toAxial (endpointQuiet t hb hd) (hb.axis 2 i)
  have old := toAxial (t.now i (by unfold i; rw [endDepth j hd]; omega)) (hb.axis 1 i)
  have m : nb i (c19Reverse d) = lead j := reverseSite _ _
  have am : (q 2).chi (lead j) 0 = gain*u := by
    rw [lead,atNeighbor t 17 (by decide)]
    norm_num [c19Weight]
  change halfLink q 2 i (c19Reverse d) = _
  rw [halfLink,weightBack,m,am,now.1,show ∀ z, dotR 0 z = 0 by simp [dotR],sub_zero]
  have eq : (q (2+1)).chi i 0 = dc q 1 i 0 := by rw [dc,old.1,sub_zero]
  rw [eq,(twoKicks t hb hd).1]
  exact linkValue _ _ _ _ _

end LightDeflection.Dynamic
