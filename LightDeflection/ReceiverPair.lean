import LightDeflection.ForwardProjection
import LightDeflection.TipPlane
noncomputable section
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1600000

namespace LightDeflection.Receiver

/-- A single exterior store suffices for both stations. -/
def transferLoss (n : ℕ) :=
  (∑ k ∈ Finset.range (76*n), convertedAt 76 n k) - held 76 n (76*n)

def penalty (n z : ℕ) (ε : ℝ) :=
  max 0 (other n (76*n) z + Real.sqrt ((n:ℝ)*ε*driveSq n z))

def pairLoad (n : ℕ) (ε : ℝ) :=
  convertedSum n (4*n) (76*n) +
    max (penalty n (2*n) ε + transferLoss n) (penalty n (4*n) ε)

def worstCost (n : ℕ) (ε : ℝ) :=
  max (passageCost n (2*n) ε) (passageCost n (4*n) ε)

theorem sharedStore (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) :
    worstCost n ε = available n (76*n) + pairLoad n ε - outerHold n (4*n) (76*n) := by
  have h (z : ℕ) (hz : 3 ≤ z) : passageCost n z ε =
      available n (76*n) - netCut n (76*n) z + penalty n z ε := by
    have a : netCut n (76*n) z + Receiver.retained n z - supplied n z =
        available n (76*n) := exactBudget n _ _ hz
    rw [passageCost,penalty,← a]
    ring
  have step : netCut n (76*n) ((4*n:ℕ):ℤ) =
      netCut n (76*n) ((2*n:ℕ):ℤ) + transferLoss n := by
    have s := stripRecord 76 n _ le_rfl
    rw [initialQuiet 76 n hn,sub_zero] at s
    simp only [netCut,Nat.cast_mul,Nat.cast_ofNat,transferLoss]
    linarith only [s]
  have out := outerBalance n (4*n) (76*n) (by omega) (by omega)
  rw [trimWork _ _ _ (by omega)] at out
  rw [worstCost,h _ (by omega),h _ (by omega),pairLoad,add_max,add_max,← max_sub_sub_right]
  congr 1 <;> linarith only [step,out]

def motionRow (q : History) (k : ℕ) (i : CubicSite) :=
  337/2 * Complex.normSq (Carrier.amp q (k+1) i - Carrier.amp q k i) + psiMotion q k i

theorem motionBound (q : History) (k : ℕ) (i : CubicSite) :
    0 ≤ motionRow q k i ∧ motionRow q k i ≤ jointEnergy q k i := by
  unfold motionRow jointEnergy Carrier.energy
  refine ⟨add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))
    (motionNonneg ..),?_⟩
  refine add_le_add ?_ le_rfl
  apply le_add_of_nonneg_right
  exact Finset.sum_nonneg fun d _ => mul_nonneg (by unfold c19Weight; split <;> norm_num)
    (div_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (by norm_num))

/-- All transverse motion in the wake, up to but excluding the moving tip. -/
def wakeMotion (n : ℕ) := rowTotal motionRow n (4*n) (2*(76*n)-4*n) (76*n)
def tipMotion (n : ℕ) :=
  337/2 * Complex.normSq (valueAt n (76*n+1) (2*((76*n:ℕ):ℤ)))

theorem motionFloor (n : ℕ) (hn : 2 ≤ n) :
    0 < tipMotion n ∧ wakeMotion n + tipMotion n ≤ outerHold n (4*n) (76*n) := by
  let N := 76*n
  let w := 2*N-4*n
  have hN : 0 < N := by unfold N; omega
  have last : 4*n+w = 2*N := by unfold w N; omega
  have z : valueAt n N (2*(N:ℤ)) = 0 := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    rw [hj]
    exact lineQuiet n j (by omega) _ (by omega)
  let f := fun j => jointEnergy (planeHistory n) N (axisCell (4*n+j))
  have tip : tipMotion n ≤ f w := by
    unfold f
    rw [last]
    apply le_trans _ (motionBound ..).2
    unfold motionRow
    apply le_add_of_le_of_nonneg _ (motionNonneg ..)
    change 337/2 * Complex.normSq (valueAt n (N+1) (2*(N:ℤ))) ≤
      337/2 * Complex.normSq (valueAt n (N+1) (depth (axisCell (2*N))) -
        valueAt n N (depth (axisCell (2*N))))
    rw [axisDepth,show ((2*N:ℕ):ℤ) = 2*(N:ℤ) by omega,z,sub_zero]
  have a : wakeMotion n ≤ ∑ j ∈ Finset.range w, f j :=
    Finset.sum_le_sum (s:=Finset.range w) fun j _ => (motionBound (planeHistory n) N (axisCell (4*n+j))).2
  refine ⟨mul_pos (by norm_num) (planeFirst n _ (by omega)),?_⟩
  apply (add_le_add a tip).trans
  rw [← Finset.sum_range_succ]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono
    (show w+1 ≤ extent (76*n) (4*n) by unfold w N extent; omega))
    (fun _ _ _ => jointNonneg ..)

theorem bothCosts (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) :
    worstCost n ε + wakeMotion n + tipMotion n ≤ available n (76*n) + pairLoad n ε ∧
    worstCost n ε < available n (76*n) + pairLoad n ε - wakeMotion n := by
  obtain ⟨p,b⟩ := motionFloor n hn
  rw [sharedStore n hn ε]
  constructor <;> linarith only [p,b]

/-- Full energy beyond the far receiver, not only its moving front.
The signed test below is necessary as well as sufficient for a strict uniform
ceiling. It does not require any separate bound on the intermediate transfer. -/
def excessStore (n : ℕ) (ε : ℝ) := outerHold n (4*n) (76*n) - pairLoad n ε

theorem uniformGap (ε : ℝ) :
    (∃ c : ℝ, c < 10 ∧ ∀ᶠ n in atTop, worstCost n ε ≤ c) ↔ sustained (fun n => excessStore n ε) := by
  constructor
  · rintro ⟨c,h,b⟩
    refine ⟨(10-c)/2,by linarith,?_⟩
    filter_upwards [eventually_ge_atTop 2,b,availableLimit.eventually_const_lt
      (show (10+c)/2 < 10 by linarith)] with n hn l a
    change (10+c)/2 < available n (76*n) at a
    unfold excessStore
    linarith only [a,l,sharedStore n hn ε]
  · rintro ⟨d,h,b⟩
    refine ⟨10-d/2,by linarith,?_⟩
    filter_upwards [eventually_ge_atTop 2,b,availableLimit.eventually
      (gt_mem_nhds (show (10:ℝ) < 10+d/2 by linarith))] with n hn l a
    change available n (76*n) < 10+d/2 at a
    change d ≤ outerHold n (4*n) (76*n) - pairLoad n ε at l
    linarith only [a,l,sharedStore n hn ε]

theorem kineticPassage {ε : ℝ} (e : 0 < ε)
    (h : sustained (fun n => wakeMotion n - pairLoad n ε))
    (s : stableTicks) (o : orderedTicks) :
    sustained (fun n => afterAt 76 n n) ∧ sustained (fun n => afterAt 76 n (2*n)) ∧
    (∀ᶠ n in atTop, passes 76 n (2*n) ∧ passes 76 n (4*n)) ∧
    (∀ᶠ n in atTop, 0 < legTime 76 n) ∧
    ∃ v : ℝ, 0 < v ∧ Tendsto (rawSpeed 76) atTop (𝓝 v) := by
  obtain ⟨d,hd,t⟩ := h
  have b : sustained (fun n => excessStore n ε) := by
    refine ⟨d,hd,?_⟩
    filter_upwards [t,eventually_ge_atTop 2] with n v hn
    obtain ⟨p,g⟩ := motionFloor n hn
    exact v.trans (sub_le_sub (by linarith only [p,g] : wakeMotion n ≤
      outerHold n (4*n) (76*n)) (le_refl _))
  obtain ⟨c,hc,f⟩ := (uniformGap ε).mpr b
  exact launchPassage e hc f s o


theorem frontFades : Tendsto tipMotion atTop (𝓝 0) := by
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/20)
    (by norm_num : (1:ℝ)/20 < 1)
  have a := (t.pow 2).const_mul (337/2)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at a
  apply squeeze_zero' _ _ a
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact (motionFloor n hn).1.le
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact mul_le_mul_of_nonneg_left ((planeLimit n (76*n) hn (by omega)).trans
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_of_le_one
      (by norm_num) (by norm_num) (by omega)) _)) (by norm_num)

/-- The receiver's drive has already started two rows of the time sum
before the first illuminated sample. This requires no passage hypothesis. -/
theorem driveStart (n m : ℕ) (hn : 0 < n) (hm : 2 ≤ m) (le : m ≤ 2*n) :
    0 < driveSq n (2*m) := by
  obtain ⟨t,rfl⟩ : ∃ t : ℕ, m = t+2 := ⟨m-2,by omega⟩
  let z : ℤ := ((2*(t+2):ℕ):ℤ)
  have a := aheadQuiet n t t hn (by omega) (z-1) (by unfold z; omega)
  have b := aheadQuiet n t t hn (by omega) (z-2) (by unfold z; omega)
  have c := lineQuiet n (t+1) hn (z-1) (by unfold z; omega)
  have step : behind n t z = -valueAt n (t+2) (2*((t+1:ℕ):ℤ)) := by
    rw [behind,a,b,c,show z-2 = 2*((t+1:ℕ):ℤ) by unfold z; omega]
    ring
  have d : 0 < Complex.normSq (behind n t z) := by
    rw [step,Complex.normSq_eq_norm_sq,norm_neg,← Complex.normSq_eq_norm_sq]
    exact planeFirst n (t+1) hn
  exact d.trans_le (Finset.single_le_sum (s:=Finset.range (76*n))
    (f:=fun k => Complex.normSq (behind n k z)) (fun _ _ => Complex.normSq_nonneg _)
    (Finset.mem_range.mpr (by omega)))

end LightDeflection.Receiver
