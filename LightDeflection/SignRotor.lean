import LightDeflection.PairFade
import LightDeflection.PairWeights
noncomputable section
namespace LightDeflection.Interference
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance LeanMetric
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming LightDeflection.PulseSpeed LightDeflection.Receiver
open LightDeflection.Marker LightDeflection.MaxwellReuse
set_option maxHeartbeats 1200000

/-- The bath rotates the area impulse in a disk that preserves a positive projection. -/
theorem rotorGap : ‖star beta * alpha * ((radius0:ℂ)^2/361) - 1/2‖ ≤ 2/5 := by
  have br : 0.59 < beta.re := by
    have H := reference_data.2.2.2.2.2.2.2
    unfold beta LeanMetric.rotor dt
    simp only
    linarith
  have ar := alphaBounds.1
  have ai := alphaBounds.2.2.1
  have bi := betaBounds.2
  have q : 0.83 < (star beta * alpha).re := by
    simp [Complex.mul_re]
    nlinarith only [ar,br,ai,bi,mul_pos (sub_pos.mpr ar) (sub_pos.mpr br),
      mul_pos (sub_pos.mpr ai) (sub_pos.mpr bi)]
  have unitQ : Complex.normSq (star beta * alpha) = 1 := by
    simp [map_mul,norm_unit reference_rotors.1,norm_unit reference_rotors.2.1]
  suffices aux : ∀ z : ℂ, 0.83 < z.re → Complex.normSq z = 1 →
      ‖z*((radius0:ℂ)^2/361) - 1/2‖ ≤ 2/5 from aux _ q unitQ
  intro z p t
  have e : Complex.normSq (z*((radius0:ℂ)^2/361) - 1/2) ≤ (2/5:ℝ)^2 := by
    simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,radius0,pow_two] at t ⊢
    linarith only [p,t]
  rw [Complex.normSq_eq_norm_sq] at e
  nlinarith only [e]

theorem timesUnit {x : ℂ} (h : LeanMetric.unit x) : ‖x‖ = 1 := by
  have u := norm_unit h
  rw [Complex.normSq_eq_norm_sq] at u
  nlinarith [norm_nonneg x]

theorem bathDisk (v c : ℂ) (hv : ‖v‖ = radius0) (hc : ‖c-alpha*v‖ < 2) :
    ‖star beta * c * star v / 361 - 1/2‖ ≤ 1/2 := by
  have r : v * star v = (radius0:ℂ)^2 := by
    rw [← hv,← Complex.ofReal_pow,← Complex.normSq_eq_norm_sq]
    exact Complex.mul_conj _
  rw [show star beta * c * star v / 361 - 1/2 =
    star beta * (c-alpha*v)*star v/361 + (star beta*alpha*((radius0:ℂ)^2/361)-1/2) by
    rw [← r];ring]
  apply (norm_add_le _ _).trans
  rw [norm_div,norm_mul,norm_mul,norm_star,norm_star,timesUnit reference_rotors.2.1,hv]
  rw [one_mul,show ‖(361:ℂ)‖ = 361 by norm_num]
  linarith only [rotorGap,mul_le_mul hc.le reference_data.2.1.le
    reference_data.1.le (by norm_num : (0:ℝ) ≤ 2)]

theorem popFloor : (1/6:ℝ) ≤ pop0^2/361 := by
  have a : 62 < bath0 := by norm_num [bath0, slope0, radius0, radial]
  rw [pop0,Real.sq_sqrt (by linarith : 0 ≤ bath0)]
  linarith


theorem halfBound (x a d : ℂ) (h : 0 ≤ dotR a x) (e : ‖d-1/2‖ ≤ 1/2) :
    -(1/8:ℝ)*Complex.normSq (x+a) ≤ dotR (d*a) (x+a) := by
  have bad : -(1/2)*‖a‖*‖x+a‖ ≤ dotR ((d-1/2)*a) (x+a) := by
    unfold dotR
    have t := Complex.abs_re_le_norm ((d-1/2)*a*star (x+a))
    rw [norm_mul,norm_mul,norm_star] at t
    linarith only [(abs_le.mp t).1,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e (norm_nonneg a))
      (norm_nonneg (x+a))]
  have split : dotR (d*a) (x+a) = dotR ((d-1/2)*a) (x+a) +
      (dotR a x + Complex.normSq a)/2 := by
    simp [dotR,Complex.mul_re,Complex.mul_im,Complex.normSq_apply]; ring
  rw [split,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
  linarith only [h,bad,sq_nonneg (2*‖a‖ - ‖x+a‖)]

theorem positiveStep (x a d : ℂ) (h : 0 ≤ dotR a x) (e : ‖d-1/2‖ ≤ 1/2) :
    Complex.normSq (Dynamic.gain*(x+a))/24 ≤
    dotR (Dynamic.gain*((pop0:ℂ)^2/361*(x+a) + d*a)) (Dynamic.gain*(x+a)) := by
  have eq (u v z : ℂ) :
      dotR (z*((pop0:ℂ)^2/361*u+v)) (z*u) =
      Complex.normSq z * (pop0^2/361*Complex.normSq u + dotR v u) := by
    simp [dotR,Complex.mul_re,Complex.mul_im,Complex.normSq_apply,pow_two]; ring
  rw [eq,map_mul]
  have t := halfBound x a d h e
  have p := mul_le_mul_of_nonneg_right popFloor (Complex.normSq_nonneg (x+a))
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (Complex.normSq_nonneg _)
  linarith

def point (k : ℕ) := axisCell (2*k+1)
def massAxis (k : ℕ) := (Stage2.history 0 (k+2)).psi (point k) 2
def clockAxis (k : ℕ) := (Stage2.history 0 (k+2)).chi (point k) 2
def liveClock (n k : ℕ) := (sample n false 0 (k+2)).chi (point k) 2
def returning (n k : ℕ) :=
  star (massAxis k) * areaDiff n 0 (k+2) (point k) / 361
def rotation (n k : ℕ) := star beta * liveClock n (k+1) * star (clockAxis k) / 361

theorem pointDepth (k : ℕ) : depth (point k) = 2*(k:ℤ)+1 := by
  rw [point,axisDepth];omega

theorem rotateP (k : ℕ) : massAxis (k+1) = beta * massAxis k := by
  rw [massAxis,massAxis,(ambient _ _).2,(ambient _ _).2,
    show k+1+2=k+2+1 by omega,pow_succ',mul_assoc]

theorem rotateC (k : ℕ) : clockAxis (k+1) = alpha * clockAxis k := by
  rw [clockAxis,clockAxis,(ambient _ _).1,(ambient _ _).1,
    show k+1+2=k+2+1 by omega,pow_succ',mul_assoc]

theorem massNorm (k : ℕ) : star (massAxis k) * massAxis k = (pop0:ℂ)^2 := by
  rw [massAxis,(ambient _ _).2,mul_comm]
  rw [show ∀ z : ℂ, z * star z = (Complex.normSq z:ℂ) from fun z => Complex.mul_conj z,
    map_mul,map_pow,norm_unit reference_rotors.2.1,one_pow,one_mul,Complex.normSq_ofReal]
  push_cast
  ring

theorem clockClose (n k : ℕ) : ‖liveClock n (k+1) - clockAxis (k+1)‖ < 2 := by
  let i := point (k+1)
  let l := k+1
  have hb : Bath (Stage2.history 0) := environment.self_of_nhds.1
  have h : 2*(l:ℤ) < depth i := by unfold i l; rw [pointDepth]; omega
  obtain ⟨a,b⟩ := untouched n l false hb i h
  have e := (axialUpdate (sampleFree n false 0) hb l i a b).2
  have al (d : C19Neighbor) (hd : 0 ≤ c19Coord 1 d + c19Coord 2 d) :=
    (untouched n l false hb (nb i d) (by rw [stepDepth]; omega)).2.2
  have small (d : C19Neighbor) : ‖(sample n false 0 (l+1)).chi (nb i d) 2 -
      (Stage2.history 0 (l+1)).chi (nb i d) 2‖ ≤ 35 := by
    have z := rimRadius n k false hb (nb i d) (by
      rw [stepDepth];have := (Dynamic.bounds d).1; unfold l at h; omega)
    exact (norm_sub_le _ _).trans (by
      change ‖(sample n false 0 (k+2)).chi (nb i d) 2‖ +
        ‖(Stage2.history 0 (k+2)).chi (nb i d) 2‖ ≤ 35
      linarith only [z.2,(hb.radius (k+2) (nb i d)).2])
  unfold liveClock clockAxis
  unfold l i at e
  rw [e,norm_mul,gainNorm]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (lapLimit i b.2 al small) (by norm_num))
    (by norm_num)

theorem rotationDisk (n k : ℕ) : ‖rotation n k - 1/2‖ ≤ 1/2 := by
  apply bathDisk
  · rw [clockAxis,(ambient _ _).1,norm_mul,norm_pow,timesUnit reference_rotors.1,
      one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos reference_data.1]
  · rw [← rotateC]
    exact clockClose n k

end LightDeflection.Interference
