import LightDeflection.BudgetWork
import LightDeflection.PulseRules
import LightDeflection.WakeBudget
noncomputable section
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1800000

namespace LightDeflection.Receiver

/-- The forward record alone. throughSite is the signed part through the receiver,
excluding links which skip it and the boundary inventory. -/
def throughSite (n z : ℕ) := netCut n (76*n) z - other n (76*n) z
def driveSq (n z : ℕ) := changeSum n (76*n) z
def projectedPassage (n z : ℕ) := pitchStep n * (throughSite n z ^ 2 / driveSq n z)

theorem flowSign (n z : ℕ) (hn : 0 < n) (hz : 2 < z) :
    passes 76 n z ↔ convertedSum n z (76*n) + max 0 (other n (76*n) z) <
        outerHold n z (76*n) := by
  change (0 < netCut n (76*n) z ∧ 0 < ∑ k ∈ Finset.range (76*n), direct n k z) ↔ _
  rw [← lt_min_iff, ← smallerFlow, twoFlows n z _ hn hz, sub_pos]

theorem drivePositive (n z : ℕ) (p : passes 76 n z) : 0 < driveSq n z := by
  have d := p.2
  by_contra! bad
  have zero : ∀ k ∈ Finset.range (76*n), behind n k z = 0 := by
    intro k hk
    have h : Complex.normSq (behind n k z) ≤ driveSq n z :=
      Finset.single_le_sum (f := fun j => Complex.normSq (behind n j z))
        (fun _ _ => Complex.normSq_nonneg _) hk
    exact Complex.normSq_eq_zero.mp (le_antisymm (h.trans bad) (Complex.normSq_nonneg _))
  have e : (∑ k ∈ Finset.range (76*n), direct n k z) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp [direct,zero k hk,dotR]
  exact d.ne' e

theorem squareLoss (n z : ℕ) (p : passes 76 n z) (t : ℝ) :
    projectedPassage n z - pitchStep n * certified n (76*n) z (netCut n (76*n) z) t =
      pitchStep n * driveSq n z * (t - throughSite n z / driveSq n z)^2 := by
  have h := (drivePositive n z p).ne'
  unfold projectedPassage certified
  change pitchStep n * (throughSite n z ^ 2 / driveSq n z) -
    pitchStep n * (2*t*throughSite n z - t^2 * driveSq n z) = _
  field_simp
  ring

theorem bestReading (n m : ℕ) (hm : m ≤ 2*n) (p : passes 76 n ((2*m:ℕ):ℤ)) :
    projectedPassage n (2*m) ≤ collectedAt 76 n m := by
  have a : 0 < throughSite n (2*m) := by
    unfold throughSite
    rw [← directSum]
    exact p.2
  let t := throughSite n (2*m) / driveSq n (2*m)
  have h := squareLoss n (2*m) p t
  rw [show t - throughSite n (2*m) / driveSq n (2*m) = 0 from sub_self _] at h
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,sub_eq_zero] at h
  rw [h]
  have u := certRead 76 n m hm _ t (div_nonneg a.le (drivePositive n _ p).le) le_rfl
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using u

def forwardBound (n m : ℕ) (ε : ℝ) :=
  convertedSum n (2*m) (76*n) + max 0 (other n (76*n) ((2*m:ℕ):ℤ)) <
    outerHold n (2*m) (76*n) ∧
  ε * driveSq n (2*m) ≤ pitchStep n * throughSite n (2*m)^2

theorem oneReceiver (m : ℕ → ℕ) (r : ∀ n, n ≤ m n ∧ m n ≤ 2*n)
    {ε : ℝ} (e : 0 < ε) (b : ∀ᶠ n in atTop, forwardBound n (m n) ε) :
    sustained (fun n => afterAt 76 n (m n)) ∧
    ∀ᶠ n in atTop, passes 76 n ((2*m n:ℕ):ℤ) := by
  have a : ∀ᶠ n in atTop, ε ≤ collectedAt 76 n (m n) ∧ passes 76 n ((2*m n:ℕ):ℤ) := by
    filter_upwards [b,eventually_ge_atTop 2] with n h hn
    have u := (r n).1
    have p := (flowSign n (2*m n) (by omega) (by omega)).mpr h.1
    refine ⟨le_trans ?_ (bestReading n (m n) (r n).2 p),p⟩
    rw [projectedPassage,← mul_div_assoc,le_div_iff₀ (drivePositive _ _ p)]
    exact h.2
  exact ⟨⟨ε/2,half_pos e,lateFloor 76 m (by decide) r e (a.mono fun _ h => h.1)⟩,
    a.mono fun _ h => h.2⟩

theorem forwardPassage {ε : ℝ} (e : 0 < ε)
    (b : ∀ᶠ n in atTop, forwardBound n n ε ∧ forwardBound n (2*n) ε)
    (s : stableTicks) (o : orderedTicks) :
    sustained (fun n => afterAt 76 n n) ∧ sustained (fun n => afterAt 76 n (2*n)) ∧
    (∀ᶠ n in atTop, passes 76 n (2*n) ∧ passes 76 n (4*n)) ∧
    (∀ᶠ n in atTop, 0 < legTime 76 n) ∧
    ∃ v : ℝ, 0 < v ∧ Tendsto (rawSpeed 76) atTop (𝓝 v) := by
  obtain ⟨a,f⟩ := oneReceiver (fun n => n) (by intro n; omega) e (b.mono fun _ h => h.1)
  obtain ⟨d,g⟩ := oneReceiver (fun n => 2*n) (by intro n; omega) e (b.mono fun _ h => h.2)
  refine ⟨a,d,?_,repeatable s o⟩
  filter_upwards [f,g] with n p q
  rw [show 2*(n:ℤ) = ((2*n:ℕ):ℤ) by omega,show 4*(n:ℤ) = ((2*(2*n):ℕ):ℤ) by omega]
  exact ⟨p,q⟩


/-- Charge the exact additional direct-flow requirement only to the
through-site test. The other test requires strictly positive net flux. -/
def passageCost (n z : ℕ) (ε : ℝ) :=
  Receiver.retained n z - supplied n z +
    max 0 (other n (76*n) z + Real.sqrt ((n:ℝ)*ε*driveSq n z))

theorem costTest (n z : ℕ) (hz : 3 ≤ z) (ε : ℝ) :
    passageCost n z ε < available n (76*n) ↔
    0 < netCut n (76*n) z ∧ Real.sqrt ((n:ℝ)*ε*driveSq n z) < throughSite n z := by
  have b : netCut n (76*n) z + Receiver.retained n z - supplied n z =
    available n (76*n) := exactBudget n _ _ hz
  rw [passageCost,← b,← lt_sub_iff_add_lt',max_lt_iff,throughSite]
  constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]

theorem costBound (n m : ℕ) (hn : 2 ≤ n) (hm : n ≤ m) (ε : ℝ)
    (h : passageCost n (2*m) ε < available n (76*n)) : forwardBound n m ε := by
  obtain ⟨net,site⟩ := (costTest _ _ (by omega) _).mp h
  have p := (Real.sqrt_nonneg _).trans_lt site
  have f : passes 76 n ((2*m:ℕ):ℤ) := by
    refine ⟨net,?_⟩
    rw [directSum]
    exact p
  refine ⟨(flowSign _ _ (by omega) (by omega)).mp f,?_⟩
  have g : (n:ℝ)*ε*driveSq n (2*m) ≤ throughSite n (2*m)^2 :=
    (Real.sqrt_lt' p).mp site |>.le
  have a := mul_le_mul_of_nonneg_left g (show 0 ≤ pitchStep n by
    unfold pitchStep PulseSpeed.mesh; positivity)
  rw [← mul_assoc,← mul_assoc,(scaledInterval 76 n (by omega)).1,one_mul] at a
  exact a

theorem launchPassage {ε c : ℝ} (e : 0 < ε) (hc : c < 10)
    (h : ∀ᶠ n in atTop, max (passageCost n (2*n) ε) (passageCost n (4*n) ε) ≤ c)
    (s : stableTicks) (o : orderedTicks) :
    sustained (fun n => afterAt 76 n n) ∧ sustained (fun n => afterAt 76 n (2*n)) ∧
    (∀ᶠ n in atTop, passes 76 n (2*n) ∧ passes 76 n (4*n)) ∧
    (∀ᶠ n in atTop, 0 < legTime 76 n) ∧
    ∃ v : ℝ, 0 < v ∧ Tendsto (rawSpeed 76) atTop (𝓝 v) := by
  refine forwardPassage e ?_ s o
  filter_upwards [h,availableLimit.eventually_const_lt hc,eventually_ge_atTop 2] with n a u hn
  obtain ⟨l,r⟩ := max_lt_iff.mp (a.trans_lt u)
  rw [show 4*n = 2*(2*n) by omega] at r
  exact ⟨costBound n n hn le_rfl ε l,costBound n _ hn (by omega) ε r⟩

end LightDeflection.Receiver
