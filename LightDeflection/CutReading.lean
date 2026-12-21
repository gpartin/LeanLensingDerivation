import LightDeflection.CutTrace
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

def changeSum (n N : ℕ) (z : ℤ) :=
  ∑ k ∈ Finset.range N, Complex.normSq (behind n k z)

def certified (n N : ℕ) (z : ℤ) (p t : ℝ) :=
  2*t*(p - other n N z) - t^2 * changeSum n N z

theorem oneSample (n m k : ℕ) (t : ℝ) :
    2*t*direct n k (2*m) - t^2 * Complex.normSq (behind n k (2*m)) ≤ linePower n m k := by
  suffices h : ∀ u v w : ℂ,
      2*t*dotR u v - t^2*Complex.normSq v ≤ Complex.normSq u + Complex.normSq w from
    h _ _ _
  intro u v w
  have a := Complex.normSq_nonneg (u - (t:ℂ)*v)
  have b := Complex.normSq_nonneg w
  simp [Complex.normSq_apply,dotR,Complex.mul_re] at a b ⊢
  linarith only [a,b]

theorem certRead (D n m : ℕ) (hm : m ≤ 2*n) (p t : ℝ)
    (ht : 0 ≤ t) (h : p ≤ netCut n (D*n) (2*m)) :
    pitchStep n * certified n (D*n) (2*m) p t ≤ collectedAt D n m := by
  have e := Finset.sum_le_sum (s := Finset.range (D*n)) (fun k _ => oneSample n m k t)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, directSum] at e
  have l : 0 ≤ linePower n m (D*n) :=
    add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  rw [collectedAt,(stationReduction D n m hm).1,lineWeight,Finset.sum_range_succ]
  apply mul_le_mul_of_nonneg_left _ (by unfold pitchStep PulseSpeed.mesh; positivity)
  unfold certified changeSum
  have j := mul_le_mul_of_nonneg_left (sub_le_sub h (le_refl (other n (D*n) (2*m)))) (show 0 ≤ 2*t by positivity)
  linarith only [e,j,l]

theorem witnessPositive {n N : ℕ} {z : ℤ} {p t : ℝ} (ht : 0 ≤ t)
    (h : 0 < certified n N z p t) (lo : p ≤ netCut n N z) :
    0 < ∑ k ∈ Finset.range N, direct n k z := by
  rw [directSum]
  have s : 0 ≤ changeSum n N z := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  by_contra! hn
  have u := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2*t)
    ((sub_le_sub lo (le_refl (other n N z))).trans hn)
  unfold certified at h
  linarith only [h,u,mul_nonneg (sq_nonneg t) s]

end LightDeflection.Receiver
