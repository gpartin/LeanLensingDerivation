import LightDeflection.Orientation
import LightDeflection.Echo
noncomputable section
namespace LightDeflection.Dynamic
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology


def tandem (j : CubicSite) : Patch := {j,back j}

theorem tandemTip (j : CubicSite) : isolated (tandem j) j := by
  refine ⟨by simp [tandem],?_⟩
  intro l h ne
  have eq : l = back j := by simpa [tandem,ne] using h
  rw [eq,retreat]

theorem tandemSymmetry (j : CubicSite) : reflected (lateral j) (tandem j) = tandem j := by
  have r : lateral (back j) = lateral j := by
    rw [back,lateralStep,show skew 14 = 0 by rfl,add_zero]
  simp [reflected,tandem,fixedMirror r,fixedMirror (j:=j) rfl]

/-- Cross-time correlation fixed entirely by the two preparation layers. -/
def initialPair (q : History) (i l : CubicSite) :=
  (dotR ((q 0).chi l 0) ((q 1).chi i 0) - dotR ((q 0).chi i 0) ((q 1).chi l 0))/2

theorem carrierPair (a : Launch) (e : ℝ) (i l : CubicSite) :
    initialPair (beam a e) i l =
      a.amp^2 * Real.sin (Wave.phaseStep direction e) *
        Real.sin (e * ((depth i:ℝ) - (depth l:ℝ))) := by
  have prod (u v) : dotR ((beam a e 0).chi u 0) ((beam a e 1).chi v 0) =
      a.amp^2 * Real.cos (waveAngle e 0 u - waveAngle e 1 v) := by
    change dotR (Wave.carrier (mode a) (waveAngle e 0 u) 0)
      (Wave.carrier (mode a) (waveAngle e 1 v) 0) = _
    simp [dotR,Wave.carrier,Wave.profile,Wave.tangent,mode,Complex.mul_re,Real.cos_sub]
    ring
  have ang (u v) : waveAngle e 0 u - waveAngle e 1 v =
      Wave.phaseStep direction e + e*((depth u:ℝ) - depth v) := by
    simp [waveAngle,LeanDirac.latticePhase,Fin.sum_univ_three,Wave.scale,direction,depth]
    ring
  rw [initialPair,prod,prod,ang,ang,← neg_sub (depth i:ℝ) (depth l:ℝ),mul_neg,
    ← sub_eq_add_neg,Real.cos_sub,Real.cos_add]
  ring

theorem preservePair (q : History) (j : CubicSite) (s : ℝ) :
    halfLink (releaseWave q (tandem j) (depth j) s) 0 j 14 = initialPair q j (back j) := by
  have h : depth (back j) ≤ depth j := by rw [retreat]; omega
  rw [halfLink,show c19Weight 14 = 1 by norm_num [c19Weight, LeanDirac.c19Weight],one_mul]
  simp [initialPair,← show back j = nb j 14 by rfl,releaseWave,cross,
    Stage1.InfiniteDynamics.evolve,join,h,
    truncateWave,tandem]

theorem invertedPair (q : History) (c : ℤ) (i l : CubicSite) :
    initialPair (backwards c q) i l = initialPair q (invertAt c i) (invertAt c l) := rfl

private theorem pairSigns (q r : History) (j : CubicSite) (s : ℝ)
    (p : 0 < initialPair q j (back j)) (n : initialPair r j (back j) < 0) :
    0 < halfLink (releaseWave q (tandem j) (depth j) s) 0 j 14 ∧
    halfLink (releaseWave r (tandem j) (depth j) s) 0 j 14 < 0 := by
  rw [preservePair,preservePair]
  exact ⟨p,n⟩

set_option maxHeartbeats 900000 in
theorem orientationTest (a : Launch) {e : ℝ} (j : CubicSite) (s : ℝ)
    (phase : 0 < Wave.phaseStep direction e) (small : Wave.phaseStep direction e < Real.pi)
    (wave : 0 < 2*e) (band : 2*e < Real.pi) :
    0 < halfLink (runHead a e (tandem j) j s) 0 j 14 ∧
    halfLink (releaseWave (backwards (depth j) (beam a e)) (tandem j) (depth j) s) 0 j 14 < 0 := by
  suffices p : 0 < initialPair (beam a e) j (back j) ∧
      initialPair (backwards (depth j) (beam a e)) j (back j) < 0 from
    pairSigns _ _ j s p.1 p.2
  rw [invertedPair,carrierPair,carrierPair]
  have rev : ∀ i, depth (invertAt (depth j) i) = 2 * depth j - depth i := by
    intro i; simp [invertAt,depth]; ring
  rw [rev,rev,retreat]
  push_cast
  rw [show e*((depth j:ℝ)-(depth j-2)) = 2*e by ring,
    show e*((2*(depth j:ℝ)-depth j)-(2*depth j-(depth j-2))) = -(2*e) by ring,Real.sin_neg,mul_neg]
  have p := mul_pos (mul_pos (sq_pos_of_ne_zero a.lit)
    (Real.sin_pos_of_pos_of_lt_pi phase small)) (Real.sin_pos_of_pos_of_lt_pi wave band)
  exact ⟨p,neg_neg_of_pos p⟩

end LightDeflection.Dynamic
