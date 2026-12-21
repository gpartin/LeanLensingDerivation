import LightDeflection.MatchBand
noncomputable section
namespace LightDeflection.Receiver
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes
open LightDeflection.EntranceTiming
set_option maxHeartbeats 1500000

open LeanMetric

def matchedSum (n z : ℕ) (c : Bool) (m N : ℕ) :=
  inPhase (if c then alpha else beta) (axialInput n z c) m N

theorem returnedSlip (w : ℂ) (u : unit w) (N : ℕ) (a b : ℂ) (h : b = w^N * a) :
    a = star w ^ N * b := by
  rw [h,← mul_assoc,← mul_pow,show star w*w = 1 from u,one_pow,one_mul]

theorem matchedReceiver (n m N : ℕ) (hm : 0 < m) (r : m ≤ 2*n) (h : m ≤ N) :
    slipC n N (2*m) = star alpha^N * (matchedSum n (2*m) true m N +
      alpha^m * (Dynamic.gain^m * ((Real.sqrt 360:ℂ) - alpha*(radius0:ℂ)))) ∧
    slipP n N (2*m) = star beta^N * matchedSum n (2*m) false m N := by
  obtain ⟨a,b⟩ := actualBand n (2*m) h
  rw [show ((2*m:ℕ):ℤ) = 2*(m:ℤ) by omega] at a b
  obtain ⟨u,v⟩ := frontSlip n m hm r
  rw [u,launchOffset] at a
  rw [v,mul_zero,sub_zero] at b
  constructor
  · apply returnedSlip _ reference_rotors.1
    unfold matchedSum
    simp only [ite_true]
    rw [a,sub_add_cancel]
  · exact returnedSlip _ reference_rotors.2.1 _ _ _ b

theorem matchedSize (n m N : ℕ) (hm : 0 < m) (r : m ≤ 2*n) (h : m ≤ N) :
    |‖slipC n N (2*m)‖ - ‖matchedSum n (2*m) true m N‖| ≤ 35*(2/361:ℝ)^m ∧
    ‖slipP n N (2*m)‖ = ‖matchedSum n (2*m) false m N‖ := by
  obtain ⟨a,b⟩ := actualBand n (2*m) h
  rw [show ((2*m:ℕ):ℤ) = 2*(m:ℤ) by omega] at a b
  obtain ⟨_,u,v⟩ := receiverSlip n m hm r
  rw [v,mul_zero,sub_zero] at b
  have t := abs_norm_sub_norm_le (alpha^N*slipC n N (2*m)) (inPhase alpha (axialInput n (2*m) true) m N)
  rw [a,sub_sub_cancel,norm_mul,norm_mul (alpha^m),norm_pow,norm_pow,phaseNorm reference_rotors.1,
      one_pow,one_pow,one_mul,one_mul] at t
  rw [← a] at t
  refine ⟨t.trans u,?_⟩
  change _ = ‖inPhase beta (axialInput n (2*m) false) m N‖
  rw [b,norm_mul,norm_pow,phaseNorm reference_rotors.2.1,one_pow,one_mul]

end LightDeflection.Receiver
