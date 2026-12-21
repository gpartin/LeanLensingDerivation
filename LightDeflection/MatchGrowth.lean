import LightDeflection.MatchSlip
import LightDeflection.MatchSource
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def phaseTail (n m N : ℕ) (c : Bool) :=
  coefficient (if c then alpha else beta) (sourceBand n (2*m) c) m N

theorem bandLength (n m N : ℕ) (c : Bool) (h : m < N) :
    ((N-m:ℕ):ℝ)*‖phaseTail n m N c‖ = ‖matchedSum n (2*m) c m N‖ := by
  have t : ((N-m:ℕ):ℝ) ≠ 0 := by exact_mod_cast Nat.sub_ne_zero_of_lt h
  rw [phaseTail,coefficient,matchedSum,nativeBand,norm_div,Complex.norm_natCast,
    mul_div_cancel₀ _ t]

theorem neededGrowth (n m N : ℕ) (hm : 0 < m) (r : m ≤ 2*n) (h : m < N) :
    ((N-m:ℕ):ℝ)*‖phaseTail n m N true‖ ≤
      ‖axisC n (N+1) (2*m)‖ + ‖axisC n N (2*m)‖ + 35*(2/361:ℝ)^m ∧
    ((N-m:ℕ):ℝ)*‖phaseTail n m N false‖ ≤
      ‖axisP n (N+1) (2*m)‖ + ‖axisP n N (2*m)‖ := by
  obtain ⟨a,b⟩ := matchedSize n m N hm r h.le
  have t {w x y : ℂ} (u : unit w) : ‖x-w*y‖ ≤ ‖x‖ + ‖y‖ := by
    simpa only [norm_mul,phaseNorm u,one_mul] using norm_sub_le x (w*y)
  rw [bandLength n m N _ h,bandLength n m N _ h,← b]
  have d : ‖slipC n N (2*m)‖ ≤ ‖axisC n (N+1) (2*m)‖ + ‖axisC n N (2*m)‖ :=
    t reference_rotors.1
  exact ⟨by linarith only [(abs_le.mp a).1,d],t reference_rotors.2.1⟩

end LightDeflection.Receiver
