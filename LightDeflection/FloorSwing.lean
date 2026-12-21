import LightDeflection.PaySignal
import LightDeflection.PayInterference
import LightDeflection.PayContact
import LightDeflection.TravelSign
import LightDeflection.SupplyTrace
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def sumMotion (n z N : ℕ) := ∑ k ∈ Finset.range (N+1), motionAt n z k

def pushTotal (n z N : ℕ) := ∑ k ∈ Finset.range N, aligned n k z

def loadTotal (n z N : ℕ) := ∑ k ∈ Finset.range N, Complex.normSq (contrast n (k+1) z)

theorem swingLimit (n z k : ℕ) :
    361 * Complex.normSq (swing n k z) ≤
      4 * (motionAt n z (k+1) + motionAt n z k) := by
  let a := transC n (k+1) z - transC n k z
  let b := transC n (k+2) z - transC n (k+1) z
  have e : swing n k z = b+a := by unfold swing a b transC; ring
  rw [e,motionAt,motionAt,show k+1+1=k+2 by rfl]
  have u := Complex.normSq_nonneg (transP n (k+2) z - transP n (k+1) z)
  have v := Complex.normSq_nonneg (transP n (k+1) z - transP n k z)
  unfold Dynamic.kinetic
  have d := pairNormSum a b
  have h := Complex.normSq_nonneg (b-a)
  unfold a b at *
  linear_combination 361*d + 361*h + 722*u + 722*v

theorem swingTotal (n z N : ℕ) :
    361 * (∑ k ∈ Finset.range N, Complex.normSq (swing n k z)) ≤ 8 * sumMotion n z N := by
  have a := Finset.sum_le_sum (s:=Finset.range N) (fun k _ => swingLimit n z k)
  rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib] at a
  have b := Finset.sum_range_sub (motionAt n z) N
  rw [Finset.sum_sub_distrib] at b
  rw [sumMotion,Finset.sum_range_succ]
  linarith only [a,b,motionPos n z 0,motionPos n z N]

theorem pushBound (n z N : ℕ) :
    (pushTotal n z N)^2 ≤ loadTotal n z N * (8/361 * sumMotion n z N) := by
  have c : 0 ≤ loadTotal n z N := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  apply costQuadratic c
  intro t
  have h (k : ℕ) : 2*t*aligned n k z - t^2*Complex.normSq (contrast n (k+1) z) ≤
      Complex.normSq (swing n k z) := by
    have a := Complex.normSq_nonneg (swing n k z - (t:ℂ)*contrast n (k+1) z)
    simp [aligned,dotR,Complex.mul_re,Complex.normSq_apply] at a ⊢
    linarith only [a]
  have a := Finset.sum_le_sum (s:=Finset.range N) (fun k _ => h k)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum] at a
  unfold pushTotal loadTotal
  linarith only [a,swingTotal n z N]

end LightDeflection.Receiver
