import LightDeflection.MarkerRead
import LightDeflection.MarkerInput
noncomputable section
namespace LightDeflection.Marker
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000
open LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LightDeflection.EntranceTiming
open LightDeflection.PulseSpeed LightDeflection.Receiver

/-- The actual forcing measured relative to the *incident* frequency. -/
def drive (n : ℕ) (x : Q) (i : CubicSite) :=
  residualKick (spin n) (x.chi i 0) (onC x i 0) (bonds i (fun j => pullC x i j 0))

theorem driveEq (n m : ℕ) (rev : Bool) (s : ℝ) (k : ℕ) :
    restoringInput (spin n) (record n m rev s) k =
    drive n (sample n rev s (k+1)) ((testShot 76 n).station m) := by
  unfold restoringInput record Carrier.amp
  rw [forced (sampleFree n rev s)]
  simp only [advance,advanceRow,(decompose (sample n rev s (k+1))
    ((testShot 76 n).station m) 0).1,drive,residualKick]
  ring

theorem dark (n m : ℕ) (rev : Bool) (s : ℝ) (hm : 0 < m) :
    record n m rev s 0 = 0 ∧ record n m rev s 1 = 0 := by
  have a : ¬ depth ((testShot 76 n).station m) ≤ 0 := by
    rw [Shot.rangeLaw]
    change ¬ (0:ℤ) + _ ≤ 0
    omega
  simp only [record,initialAmp n 0 (.inl rfl),initialAmp n 1 (.inr rfl),a,
    false_and,ite_false,and_self]

theorem integrate (n N : ℕ) (x : ℕ → ℂ) (a : x 0 = 0) (b : x 1 = 0) :
    (1-spin n^2) * (∑ k ∈ Finset.range (N+1), demod n x k) =
    spin n * (∑ k ∈ Finset.range (N+1), track (star (spin n))
      (restoringInput (spin n) x) k) - spin n^2 * demod n x N := by
  have e (k : ℕ) : track (star (spin n)) (restoringInput (spin n) x) k =
      spin n^k * stepSlip (spin n) x k := by
    rw [slipTrack _ (spinUnit n)]
    simp [stepSlip,a,b]
  simp_rw [e]
  induction N with
  | zero => simp [demod,stepSlip,a,b]
  | succ k ih =>
    rw [Finset.sum_range_succ _ (k+1),Finset.sum_range_succ _ (k+1),mul_add,ih]
    simp only [demod,stepSlip,pow_succ]
    ring

def residue (n m : ℕ) (rev : Bool) (s : ℝ) :=
  spin n * (∑ k ∈ Finset.range (76*n+1), track (star (spin n))
    (fun j => drive n (sample n rev s (j+1)) ((testShot 76 n).station m)) k) -
    spin n^2 * demod n (record n m rev s) (76*n)

def factor (n : ℕ) := (1-spin n^2) * ((↑(76*n:ℕ):ℂ)+1)

theorem responseLaw (n m : ℕ) (rev : Bool) (s : ℝ) (hm : 0 < m) :
    factor n * response n m rev s = residue n m rev s := by
  have hp : (↑(76*n:ℕ):ℂ)+1 ≠ 0 := by exact_mod_cast (by omega : 76*n+1 ≠ 0)
  obtain ⟨a,b⟩ := dark n m rev s hm
  rw [factor,response,mean,mul_assoc,mul_div_cancel₀ _ hp,integrate _ _ _ a b,
    show restoringInput (spin n) (record n m rev s) =
      (fun j => drive n (sample n rev s (j+1)) ((testShot 76 n).station m)) from
      funext (driveEq n m rev s)]
  rfl

end LightDeflection.Marker
