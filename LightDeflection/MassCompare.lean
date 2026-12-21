import LightDeflection.MassResponse
noncomputable section
namespace LightDeflection.Matter
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open Stage2
open scoped LeanEinstein.Stage2

/-- Candidate ratios for an outer-wave ruler. Neither is stipulated to be GM. -/
def localRatio := localScale / F
def fixedRatio := fixedScale / F

theorem algebra :
    0.45636311 < localScale ∧ localScale < 0.45636312 ∧
    0.58819 < fixedScale ∧ fixedScale < 0.58821 := by
  norm_num [localScale,fixedScale,X,H,g,U,M,bath,Stage2.slope,w]

theorem ratioBounds :
    0.34288 < localRatio ∧ localRatio < 0.34289 ∧
    0.4419 < fixedRatio ∧ fixedRatio < 0.4420 := by
  obtain ⟨a,b,c,d⟩ := algebra
  obtain ⟨l,u⟩ := rootBracket
  have f : 0 < F := by linarith
  unfold localRatio fixedRatio
  rw [lt_div_iff₀ f,div_lt_iff₀ f,lt_div_iff₀ f,div_lt_iff₀ f]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem distinctScale : 0 < localScale ∧ localScale < fixedScale := by
  obtain ⟨a,b,c,_⟩ := algebra
  constructor <;> linarith

theorem inward (i : CubicSite) {b : ℤ} (hb : 0 < b) (hi : lateral i < b)
    (h : i ≠ 0) (hm : mirror b i ≠ 0) :
    0 < deriv (reading tuned (mirror b i) i) 0 ∧
    deriv (reading tuned (mirror b i) i) 0 < deriv (reading uniform (mirror b i) i) 0 := by
  obtain ⟨p,q⟩ := twoReadings _ _ hm h
  rw [p.deriv,q.deriv]
  have z : 0 < dclock i - dclock (mirror b i) :=
    sub_pos.mpr (div_lt_div_of_pos_right (greenOrder hb i hi) (by norm_num))
  exact ⟨mul_pos distinctScale.1 z,mul_lt_mul_of_pos_right distinctScale.2 z⟩

/-- A potential reconstructed by summing first-order current differences. -/
def potential (m : ℝ) (i : CubicSite) := m * dclock i

theorem differences (i j : CubicSite) (hi : i ≠ 0) (hj : j ≠ 0) :
    deriv (reading tuned i j) 0 = potential localScale j - potential localScale i ∧
    deriv (reading uniform i j) 0 = potential fixedScale j - potential fixedScale i := by
  obtain ⟨a,b⟩ := twoReadings _ _ hi hj
  rw [a.deriv,b.deriv,potential,potential,potential,potential,mul_sub,mul_sub]
  exact ⟨rfl,rfl⟩

theorem farCalibration (m : ℝ) :
    Tendsto (fun i => latticeRadius i * potential m i) cofinite (𝓝 (m*mu)) := by
  have z := (measured_point_response 0).2.2.const_mul m
  apply z.congr
  intro i
  rw [((measured_point_response 0).2.1 i).deriv]
  unfold potential dclock
  ring

theorem actualMixture :
    -2.203 < combined Boundary.share / localRatio ∧ combined Boundary.share / localRatio < -2.195 ∧
    -1.710 < combined Boundary.share / fixedRatio ∧ combined Boundary.share / fixedRatio < -1.703 := by
  obtain ⟨a,b,c,d⟩ := ratioBounds
  obtain ⟨x,y⟩ := Boundary.net
  have l : 0 < localRatio := by linarith
  have f : 0 < fixedRatio := by linarith
  rw [lt_div_iff₀ l,div_lt_iff₀ l,lt_div_iff₀ f,div_lt_iff₀ f]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem needed (w : ℝ) :
    (combined w / localRatio = -4 → 0.680 < w ∧ w < 0.681) ∧
    (combined w / fixedRatio = -4 → 0.872 < w ∧ w < 0.874) := by
  obtain ⟨a,b,c,d⟩ := ratioBounds
  obtain ⟨x,y⟩ := coefficient
  have l : 0 < localRatio := by linarith
  have f : 0 < fixedRatio := by linarith
  rw [div_eq_iff l.ne',div_eq_iff f.ne']
  have q : combined w = -2*eta - w*(2+2*(-2*eta)) := by unfold combined innerEta;ring
  have p : 0 < 2+2*(-2*eta) := by linarith
  rw [q]
  constructor <;> intro h <;> constructor
  · apply lt_of_mul_lt_mul_right _ p.le; linarith
  · apply lt_of_mul_lt_mul_right _ p.le; linarith
  · apply lt_of_mul_lt_mul_right _ p.le; linarith
  · apply lt_of_mul_lt_mul_right _ p.le; linarith
end LightDeflection.Matter
