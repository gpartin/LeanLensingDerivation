import LightDeflection.CycleSignal
import LightDeflection.CycleTest
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

/-- Sum with the phase of the conjugate oscillator removed. -/
def inPhase (w : ℂ) (f : ℕ → ℂ) (m N : ℕ) :=
  ∑ k ∈ Finset.Ico m N, w^(k+1) * f k

def coefficient (w : ℂ) (f : ℕ → ℂ) (m N : ℕ) :=
  inPhase w f m N / ((N-m:ℕ):ℂ)

theorem bandTrack (w : ℂ) (f : ℕ → ℂ) {m N : ℕ} (h : m ≤ N) :
    inPhase w f m N = track (star w) f N - track (star w) f m := by
  simp only [inPhase,Finset.sum_Ico_eq_sub _ h,track,star_star]

theorem removeMatched {w : ℂ} (u : unit w) (f : ℕ → ℂ) {m N : ℕ} (h : m < N) (a : ℂ) :
    inPhase w (fun k => f k - (star w)^(k+1)*a) m N = 0 ↔
    a = coefficient w f m N := by
  have e : ((N-m:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.sub_ne_zero_of_lt h
  have d : inPhase w (fun k => (star w)^(k+1)*a) m N = ((N-m:ℕ):ℂ)*a := by
    rw [bandTrack _ _ h.le,matchedDrive w u,matchedDrive w u,Nat.cast_sub h.le,sub_mul]
  have q : inPhase w (fun k => f k - (star w)^(k+1)*a) m N =
      inPhase w f m N - inPhase w (fun k => (star w)^(k+1)*a) m N := by
    simp only [inPhase,mul_sub,Finset.sum_sub_distrib]
  rw [q,d,sub_eq_zero,coefficient,eq_div_iff e,mul_comm a,eq_comm]

theorem bandSlip (w : ℂ) (u : unit w) (x : ℕ → ℂ) {m N : ℕ} (h : m ≤ N) :
    inPhase w (restoringInput w x) m N =
      w^N * stepSlip w x N - w^m * stepSlip w x m := by
  rw [bandTrack _ _ h,slipTrack w u,slipTrack w u,add_sub_add_left_eq_sub]

theorem actualBand (n z : ℕ) {m N : ℕ} (h : m ≤ N) :
    inPhase alpha (axialInput n z true) m N =
      alpha^N*slipC n N z - alpha^m*slipC n m z ∧
    inPhase beta (axialInput n z false) m N =
      beta^N*slipP n N z - beta^m*slipP n m z := by
  rw [(axisDrives n z).1,(axisDrives n z).2]
  exact ⟨bandSlip _ reference_rotors.1 _ h, bandSlip _ reference_rotors.2.1 _ h⟩

end LightDeflection.Receiver
