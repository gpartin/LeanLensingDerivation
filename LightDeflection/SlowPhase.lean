import LightDeflection.Inner
import LightDeflection.Point
noncomputable section
namespace LightDeflection.SlowPhase
open Filter Topology LeanMetric.Rays LeanEinstein LeanEinstein.Stage2
open scoped LeanEinstein.Stage2
def phase (m b L z s : ℝ) := z + s*correction innerEta m b L z
def longitudinal (m b z s : ℝ) := 1+s*(innerEta*m/dist b z)
def transverse (m b L z s : ℝ) := s*heading innerEta m b L z
theorem phaseGradient {b : ℝ} (hb : 0 < b) (m L z s : ℝ) :
    HasDerivAt (fun x => phase m b L x s) (longitudinal m b z s) z ∧
    HasDerivAt (fun y => phase m y L z s) (transverse m b L z s) b := by
  obtain ⟨a,d⟩ := gradient innerEta m L z hb
  exact ⟨(hasDerivAt_id' z).add (a.const_mul s), (d.const_mul s).const_add z⟩
def defect (m b L z s : ℝ) :=
  longitudinal m b z s ^ 2 + transverse m b L z s ^ 2 - innerIndex (s*(m/dist b z))
set_option maxHeartbeats 1500000 in
theorem firstOrder (m b L z : ℝ) :
    defect m b L z 0 = 0 ∧ HasDerivAt (defect m b L z) 0 0 := by
  constructor
  · simp [defect,longitudinal,transverse,innerResponse.1]
  have a := (((hasDerivAt_id' (0:ℝ)).mul_const (innerEta*m/dist b z)).const_add 1).pow 2
  have d := ((hasDerivAt_id' (0:ℝ)).mul_const (heading innerEta m b L z)).pow 2
  have e : HasDerivAt innerIndex (2*innerEta) (0*(m/dist b z)) := by rw [zero_mul]; exact innerResponse.2
  have h := (a.add d).sub (e.comp 0 ((hasDerivAt_id' (0:ℝ)).mul_const (m/dist b z)))
  simp only [zero_mul,one_mul,add_zero,Nat.cast_ofNat,Nat.reduceSub,pow_one,
    mul_one,mul_zero] at h
  rw [show 2 * (innerEta*m/dist b z) - 2*innerEta*(m/dist b z) = 0 by ring] at h
  exact h

set_option maxHeartbeats 1500000 in
/-- Use the same measured point clock on each mesh, with the slow index.
The equality to the smaller root is innerIsMetric. -/
theorem pointLimit (n : ℕ) (a : ℕ → ℝ) (i : ℕ → Site)
    (ha : ∀ j, 0 < a j) (mesh : Tendsto a atTop (𝓝 0))
    {d : ℝ} (hd : 0 < d)
    (sep : Tendsto (fun j => a j*latticeRadius (i j)) atTop (𝓝 d)) :
    Tendsto (fun j => deriv (fun s => innerIndex (relativeDent (s/a j) n (i j))) 0)
      atTop (𝓝 (2*innerEta*(mu/d))) := by
  have lim := (continuum_point n a i ha mesh hd sep).const_mul (2*innerEta)
  apply lim.congr'
  filter_upwards with j
  have r0 : relativeDent 0 n (i j) = 0 := by
    have e := (point_histories.self_of_nhds.2 n).2.1 (i j)
    unfold relativeDent bodyDent
    rw [show V37CycleClockLoad.clock (bodyHistory c19SliceKernel 0 n) (i j) = _ from e]
    norm_num [radius]
  have dc := (measured_point_response n).2.1 (i j)
  have dc' : HasDerivAt (fun t => relativeDent t n (i j)) (c19SliceKernel (i j)/χref) ((0:ℝ)/a j) := by
    rw [zero_div]
    exact dc
  have hc := dc'.comp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).div_const (a j))
  have di : HasDerivAt innerIndex (2*innerEta) (relativeDent (0/a j) n (i j)) := by
    rw [zero_div,r0]; exact innerResponse.2
  have raw := di.comp 0 hc
  simp only [Function.comp_def] at hc raw
  rw [hc.deriv,raw.deriv]
end LightDeflection.SlowPhase
