import LightDeflection.LateWeight
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

def trailMass (p : Shot) (m N : ℕ) :=
  ∑ k ∈ Finset.Ico m N, (p.tailScore m (k+1))^2

def seedError (p : Shot) (m : ℕ) := 2*(1/20:ℝ)^m*p.scale

theorem pairBounds (p : Shot) (m k : ℕ) (hm : 0 < m) :
    powerAt p m 0 k ≤ 13 * ((p.tailScore m k)^2 + seedError p m ^ 2) ∧
    (p.tailScore m (k+1))^2 ≤
      24 * (powerAt p m 0 k + powerAt p m 0 (k+1)) + 3 * seedError p m ^ 2 := by
  have l := (p.trail hm k).1
  have r := (p.trail hm (k+1)).2
  change 0.4*p.read m k ≤ p.tailScore m k + seedError p m at l
  change p.tailScore m (k+1) ≤ 2*(p.read m k+p.read m (k+1)) + seedError p m at r
  have rp : 0 ≤ p.read m k := by unfold Shot.read size; positivity
  have tp : 0 ≤ p.tailScore m (k+1) := by unfold Shot.tailScore wakeAt later remainder; positivity
  constructor
  · have b := pow_le_pow_left₀ (by positivity) l 2
    nlinarith only [b,(powerBounds p m k).2,sq_nonneg (p.tailScore m k - seedError p m),
      sq_nonneg (p.tailScore m k),sq_nonneg (seedError p m)]
  · have b := pow_le_pow_left₀ tp r 2
    nlinarith only [b,(powerBounds p m k).1,(powerBounds p m (k+1)).1,
      sq_nonneg (2*p.read m k-2*p.read m (k+1)),sq_nonneg (2*p.read m k-seedError p m),
      sq_nonneg (2*p.read m (k+1)-seedError p m)]


def latePower (p : Shot) (m N : ℕ) :=
  ∑ k ∈ Finset.Ico m N, powerAt p m 0 (k+1)

def errors (p : Shot) (m N : ℕ) :=
  ((N-m:ℕ):ℝ) * seedError p m ^ 2

theorem shiftedPower (p : Shot) (m N : ℕ) (h : m ≤ N) :
    latePower p m N = (∑ k ∈ Finset.Ico m N, powerAt p m 0 k) +
      powerAt p m 0 N - powerAt p m 0 m := by
  have f (t : ℕ) := (Finset.sum_range_succ (powerAt p m 0) t).symm.trans
    (Finset.sum_range_succ' (powerAt p m 0) t)
  rw [latePower,Finset.sum_Ico_eq_sub _ h,Finset.sum_Ico_eq_sub _ h]
  linarith only [f N,f m]

end LightDeflection.Receiver
