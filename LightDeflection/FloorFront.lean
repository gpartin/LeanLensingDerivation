import LightDeflection.PaySignal
import LightDeflection.PayInterference
import LightDeflection.PayContact
import LightDeflection.PayWindow
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

/-- Both transverse components on the moving boundary, with no station cutoff. -/
theorem movingPower (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    linePower n k k ≤ ((1/20:ℝ)^k)^2 := by
  let D := 2*k
  let p := testShot D n
  have g : ∀ r, |p.station k r| + k ≤ ((D:ℤ)+3)*n := by
    intro r
    change |nose 0 k r| + k ≤ _
    rw [onAxis,add_mul]
    have b : 2*(k:ℤ) ≤ (D:ℤ)*n := by exact_mod_cast (Nat.le_mul_of_pos_right D hn)
    fin_cases r <;> simp <;> omega
  have d : depth (p.station k) = 2*(k:ℤ) := by rw [p.rangeLaw,show depth p.j = 0 by rfl,zero_add]
  have u := (exactInside D n k _ g).2
  have t : powerAt p k 0 k = linePower n k k := by
    change signalPower ((p.run (k+1)).chi (p.station k)) ((p.run (k+1)).psi (p.station k)) = _
    rw [u.2,u.1]
    simp only [spread,Function.comp_apply,d,linePower]
  have a := (p.firstBand hk).2
  rw [show p.scale = 1 by norm_num [p,Shot.scale,testShot,exampleLaunch],mul_one] at a
  rw [← t]
  exact (powerBounds _ _ _).2.trans (pow_le_pow_left₀ (by unfold Shot.read size; positivity) a 2)

theorem frontBudget (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    0 < motionAt n (2*k) k ∧ motionAt n (2*k) k ≤ contactAllowance k := by
  refine ⟨(firstPositive n k hn hk).2,?_⟩
  rw [firstMotion _ _ hn hk,contactAllowance]
  exact mul_le_mul_of_nonneg_left (movingPower n k hn hk) (by norm_num)

theorem contactOnly (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    exteriorPay n (2*m) m - exteriorTaken n (2*m) m = motionAt n (2*m) m := by
  rw [regionBalance _ _ _ hn (by omega),firstMotion n m hn hm]
  exact oneLayer n m m hn hm le_rfl

end LightDeflection.Receiver
