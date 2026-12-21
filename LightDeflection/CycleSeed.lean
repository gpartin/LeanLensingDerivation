import LightDeflection.CycleAxis
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

open LeanEinstein.Stage2
open scoped LeanEinstein.Stage2

theorem launchOffset (n : ℕ) :
    tipShift (testShot 76 n) 0 = (Real.sqrt 360 : ℂ) - alpha*(radius0:ℂ) := by
  have a := congrFun (stationExact 76 n 0 0 (by omega) (by omega)).2 2
  have b : tipAxis (testShot 76 n) 0 = (Real.sqrt 360 : ℂ) := by
    apply a.trans
    change (slabInput n 1).chi (2*((0:ℕ):ℤ)) 2 = _
    apply Complex.ext <;>
      simp [slabInput,Wave.carrier,Wave.profile,Wave.tangent,mode,exampleLaunch]
  rw [tipShift,b,(ambient _ _).1,pow_one]

theorem receiverSlip (n m : ℕ) (hm : 0 < m) (h : m ≤ 2*n) :
    2*(2/361:ℝ)^m < ‖slipC n m (2*m)‖ ∧
      ‖slipC n m (2*m)‖ ≤ 35*(2/361:ℝ)^m ∧ slipP n m (2*m) = 0 := by
  obtain ⟨a,b⟩ := frontSlip n m hm h
  rw [a,launchOffset,norm_mul,norm_pow,gainNorm]
  have x := reference_data
  have u : ‖alpha*(radius0:ℂ)‖ = radius0 := by
    rw [norm_mul,phaseNorm reference_rotors.1,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos x.1]
  have r : ‖(Real.sqrt 360:ℂ)‖ = Real.sqrt 360 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  have l := abs_norm_sub_norm_le (Real.sqrt 360:ℂ) (alpha*(radius0:ℂ))
  have v := norm_sub_le (Real.sqrt 360:ℂ) (alpha*(radius0:ℂ))
  rw [r,u] at l v
  have g : 18 < Real.sqrt 360 := by norm_num [Real.lt_sqrt]
  have t : Real.sqrt 360 < 19 := by norm_num [Real.sqrt_lt]
  refine ⟨?_,?_,b⟩
  · rw [mul_comm 2]
    exact mul_lt_mul_of_pos_left (by linarith only [le_abs_self (Real.sqrt 360-radius0),l,g,x.2.1]) (by positivity)
  · rw [mul_comm 35]
    exact mul_le_mul_of_nonneg_left (by linarith only [v,t,x.2.1]) (by positivity)

end LightDeflection.Receiver
