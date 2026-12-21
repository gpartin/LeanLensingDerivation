import LightDeflection.MarkerShot
noncomputable section
namespace LightDeflection.Marker
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000
open LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LightDeflection.EntranceTiming
open LightDeflection.PulseSpeed LightDeflection.Receiver

def mean (x : ℕ → ℂ) (N : ℕ) :=
  (∑ k ∈ Finset.range (N+1), x k) / ((N:ℂ)+1)

theorem centered (x : ℕ → ℂ) (N : ℕ) :
    ∑ k ∈ Finset.range (N+1), (x k - mean x N) = 0 := by
  have h : (N:ℂ)+1 ≠ 0 := by exact_mod_cast (by omega : N+1 ≠ 0)
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one,mean,mul_div_cancel₀ _ h,sub_self]

theorem separate (x : ℕ → ℂ) (N : ℕ) :
    ∑ k ∈ Finset.range (N+1), Complex.normSq (x k) =
      ((N:ℝ)+1)*Complex.normSq (mean x N) +
        ∑ k ∈ Finset.range (N+1), Complex.normSq (x k - mean x N) := by
  let a := mean x N
  have ortho : ∑ k ∈ Finset.range (N+1), ((x k-a)*star a).re = 0 := by
    rw [← Complex.re_sum,← Finset.sum_mul,centered,zero_mul]
    rfl
  have e (k) : Complex.normSq (x k) = Complex.normSq a + Complex.normSq (x k-a) +
      2*((x k-a)*star a).re := by
    simp [Complex.normSq_apply,Complex.mul_re]
    ring
  simp only [e,Finset.sum_add_distrib,← Finset.mul_sum,ortho,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_zero,add_zero,a]

def spin (n : ℕ) := Receiver.tone (stepAngle n)

theorem toneProduct (x y : ℝ) : Receiver.tone x * Receiver.tone y = Receiver.tone (x+y) := by
  apply Complex.ext <;>
    simp [Receiver.tone,Wave.carrier,Wave.profile,Wave.tangent,mode,exampleLaunch,
      Complex.mul_re,Complex.mul_im,Real.cos_add,Real.sin_add]
  ring

theorem spinPower (n k : ℕ) : spin n ^ k = Receiver.tone (k * stepAngle n) := by
  induction k with
  | zero => apply Complex.ext <;> simp [Receiver.tone,Wave.carrier,Wave.profile,Wave.tangent,mode,exampleLaunch]
  | succ k ih => rw [pow_succ,ih,spin,toneProduct];push_cast;ring_nf

theorem tuned (n k : ℕ) (rev : Bool) (i : CubicSite) :
    spin n ^ k * (signal n rev k).chi i 0 =
      Receiver.tone (if rev then -phase n i else phase n i) := by
  rw [signalAt,spinPower]
  change Receiver.tone _ * Receiver.tone _ = _
  rw [toneProduct];congr 1;ring

theorem spinUnit (n : ℕ) : LeanMetric.unit (spin n) := by
  unfold LeanMetric.unit
  rw [mul_comm]
  exact (Complex.mul_conj (spin n)).trans (by rw [spin,toneUnit,Complex.ofReal_one])

def demod (n : ℕ) (x : ℕ → ℂ) (k : ℕ) := spin n ^ (k+1) * x (k+1)

theorem calibration (n N : ℕ) (rev : Bool) (i : CubicSite) :
    mean (demod n (fun k => (signal n rev k).chi i 0)) N =
      Receiver.tone (if rev then -phase n i else phase n i) := by
  have h : (N:ℂ)+1 ≠ 0 := by exact_mod_cast (by omega : N+1 ≠ 0)
  simp only [mean,demod,tuned,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one]
  field_simp

theorem demodPower (n : ℕ) (x : ℕ → ℂ) (k : ℕ) :
    Complex.normSq (demod n x k) = Complex.normSq (x (k+1)) := by
  rw [demod,map_mul,map_pow,spin,toneUnit,one_pow,one_mul]

end LightDeflection.Marker
