import LightDeflection.ForwardPassage
noncomputable section
namespace LightDeflection.Dynamic.Flyby.Aperture
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology

/-- One sufficient test, deliberately rounded. The hypotheses concern
the same source-off flux and one-sided moment rates as the apparatus. -/
structure At26 (r : Run) (b : ℤ) : Prop where
  inlet : 0.122 < direction r plus 2 mass 0 26
  outlet : direction r plus 4 mass 0 26 < 0.0604
  nearMoment : -0.00268 < forwardRate r 2 (offset b) 26
  farMoment : forwardRate r 4 (offset b) 26 < -0.00502

private theorem compare {x p q : ℝ} (h : 0 < q)
    (a : 0.122 < x)
    (c : -0.00268 < p) (d : q < 0.0754)
    {v w u : ℝ} (l : x - 0.03 ≤ u)
    (j : p - 0.00066 ≤ v) (k : w ≤ -0.00377) :
    (w/q-v/u)/2 < -0.006 := by
  have hu : 0 < u := by linarith only [a,l]
  have left : -0.037 < v/u := (lt_div_iff₀ hu).mpr (by linarith only [a,c,l,j])
  have right : w/q < -0.049 := (div_lt_iff₀ h).mpr (by linarith only [d,k])
  linarith only [left,right]

attribute [local irreducible] forwardRate direction totalRate

theorem sufficient {r : Run} {b : ℤ} (sym : reflected b r.A = r.A)
    (x : PassageRight r 2 b) (y : PassageRight r 4 b) (data : At26 r b)
    (a : direction r plus 2 mass 0 26 - 0.03 ≤ x.power)
    (c : y.power ≤ direction r plus 4 mass 0 26 + 0.015)
    (m : (∑' n, x.armBound (n+26)) ≤ 0.00066)
    (n : (∑' j, y.armBound (j+26)) ≤ 0.00125) :
    (x.whole sym).response (y.whole sym) 2 < -0.006 := by
  have xm := (forwardComplete r 2 (offset b) (PassageRight.zeroMoment sym) x.arm).2.2 26
  have ym := (forwardComplete r 4 (offset b) (PassageRight.zeroMoment sym) y.arm).2.2 26
  have l := (abs_le.mp (xm.trans m)).1
  have u := (abs_le.mp (ym.trans n)).2
  simp only [Reading.response,Reading.gain,PassageRight.whole,completion,sub_self,tsum_zero,add_zero]
  exact compare y.positive data.inlet data.nearMoment
    (by linarith only [c,data.outlet]) a (by linarith only [l]) (by linarith only [u,data.farMoment])

end LightDeflection.Dynamic.Flyby.Aperture
