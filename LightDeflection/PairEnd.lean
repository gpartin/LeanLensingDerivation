import LightDeflection.MarkerFlow
noncomputable section
namespace LightDeflection.Marker
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000
open LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LightDeflection.EntranceTiming
open LightDeflection.PulseSpeed LightDeflection.Receiver

/-- Reconstruct the last phase-corrected sample from the track, keeping
the phase of every earlier drive. -/
theorem endFromTrack (n N : ℕ) (x : ℕ → ℂ) (a : x 0 = 0) (b : x 1 = 0) :
    demod n x N = spin n * ∑ k ∈ Finset.range (N+1),
      (spin n^2)^(N-k) * track (star (spin n)) (restoringInput (spin n) x) k := by
  have t (k : ℕ) : track (star (spin n)) (restoringInput (spin n) x) k =
      spin n^k * stepSlip (spin n) x k := by
    rw [slipTrack _ (spinUnit n)]
    simp [stepSlip,a,b]
  induction N with
  | zero => simp [demod,track,b]
  | succ N ih =>
    let T := track (star (spin n)) (restoringInput (spin n) x)
    have g : ∑ k ∈ Finset.range (N+1), (spin n^2)^(N+1-k) * T k =
        spin n^2 * ∑ k ∈ Finset.range (N+1), (spin n^2)^(N-k) * T k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have := Finset.mem_range.mp hk
      rw [show N+1-k = N-k+1 by omega,pow_succ',mul_assoc]
    unfold T at g
    rw [Finset.sum_range_succ _ (N+1),g,Nat.sub_self,pow_zero,one_mul,t,mul_add,
      mul_left_comm (spin n) (spin n^2),← ih]
    simp only [demod,stepSlip,pow_succ]
    ring

def inputs (n m : ℕ) (rev : Bool) (s : ℝ) (j : ℕ) :=
  drive n (sample n rev s (j+1)) ((testShot 76 n).station m)

def kernel (n N k : ℕ) := spin n * (1 - (spin n^2)^(N-k+1))
def fromForces (n N : ℕ) (f : ℕ → ℂ) :=
  ∑ k ∈ Finset.range (N+1), kernel n N k * track (star (spin n)) f k

theorem onlyForces (n m : ℕ) (rev : Bool) (s : ℝ) (hm : 0 < m) :
    residue n m rev s = fromForces n (76*n) (inputs n m rev s) := by
  obtain ⟨a,b⟩ := dark n m rev s hm
  have e : restoringInput (spin n) (record n m rev s) = inputs n m rev s :=
    funext (driveEq n m rev s)
  rw [residue,endFromTrack _ _ _ a b,e,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  change spin n * track (star (spin n)) (inputs n m rev s) k - _ = _
  simp only [kernel,pow_succ]
  ring

def delta (n m : ℕ) (s : ℝ) (j : ℕ) :=
  inputs n m false s j - inputs n m true s j

theorem paired (n m : ℕ) (s : ℝ) (hm : 0 < m) :
    residue n m false s - residue n m true s = fromForces n (76*n) (delta n m s) := by
  rw [onlyForces _ _ _ _ hm,onlyForces _ _ _ _ hm]
  simp only [fromForces,track,delta,mul_sub,Finset.sum_sub_distrib]

theorem zeroPrefix (n m : ℕ) (s : ℝ) (j : ℕ) (hj : j < m) : delta n m s j = 0 := by
  let i := (testShot 76 n).station m
  have z : depth i = 2*(m:ℤ) := by unfold i; rw [Shot.rangeLaw]; change 0 + _ = _; ring
  obtain ⟨a,b⟩ := commonLayers n s j i (by omega)
  have c := (commonLayers n s (j+1) i (by omega)).2
  rw [delta,inputs,inputs,← driveEq,← driveEq]
  change restoringInput (spin n) (record n m false s) j -
    restoringInput (spin n) (record n m true s) j = 0
  unfold restoringInput record Carrier.amp
  unfold i at a b c
  rw [a.2,b.2,c.2,sub_self]

end LightDeflection.Marker
