import LightDeflection.MarkerInput
import LightDeflection.MarkerDetector
noncomputable section
namespace LightDeflection.Marker
open Filter Topology LeanEinstein Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 LeanEinstein.V37WeakSourceBalance
open LightDeflection.Dynamic
set_option maxHeartbeats 1600000
open LightDeflection.Dynamic.Flyby LightDeflection.Dynamic.Flyby.Modes LightDeflection.EntranceTiming
open LightDeflection.PulseSpeed LightDeflection.Receiver

def reverseLinks (n k z : ℕ) (t : ℤ) :=
  ∑ d, if depth (nb (axisCell z) d) < t then
    Carrier.flow (sample n true 0) k (axisCell z) d else 0

def reverseCut (n z : ℕ) :=
  ∑ k ∈ Finset.range (76*n), (reverseLinks n k z z + reverseLinks n k (z+1) z)

def commonFlow (n z : ℕ) := (actualCut n z + reverseCut n z)/2
def oddFlow (n z : ℕ) := (actualCut n z - reverseCut n z)/2
def transfer (n z : ℕ) := oddFlow n z / feedIn n

theorem netSplit (n z : ℕ) (h : 0 < feedIn n) :
    actualCut n z = commonFlow n z + feedIn n * transfer n z := by
  rw [transfer,mul_div_cancel₀ _ h.ne',commonFlow,oddFlow]
  ring

theorem transferLimit (z : ℕ → ℕ) (t : ℝ) :
    Tendsto (fun n => transfer n (z n)) atTop (𝓝 t) ↔
    Tendsto (fun n : ℕ => (n:ℝ)*oddFlow n (z n)) atTop (𝓝 (incidentScale*t)) := by
  constructor
  · intro a
    apply (inputLimit.mul a).congr'
    filter_upwards [nonzeroInput] with n hn
    rw [transfer,mul_assoc,mul_div_cancel₀ _ hn.ne']
  · intro a
    have b := a.div inputLimit scalePositive.ne'
    rw [mul_div_cancel_left₀ _ scalePositive.ne'] at b
    apply b.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Pi.div_apply, transfer]
    rw [mul_div_mul_left _ _ (by positivity : (n:ℝ) ≠ 0)]

theorem directionalPass (n z : ℕ) (hn : 2 ≤ n) (hz : 3 ≤ z) (le : z ≤ 4*n)
    (h : 0 < feedIn n) :
    passes 76 n z ↔
      (max 0 (other n (76*n) z) - commonFlow n z) / feedIn n < transfer n z := by
  have a := meterBudget n z hn hz le
  rw [netSplit n z h] at a
  rw [stationPass n z hz,shortfall,div_lt_iff₀ h]
  constructor <;> intro g <;> linarith

theorem firstScale (s : ℝ) : Tendsto
    (fun n : ℕ => (n:ℝ)^2 * Complex.normSq (contrast n s 2 (axisCell 1)))
    atTop (𝓝 (4 * (2/361:ℝ)^2)) := by
  have a : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
  have b := (Joint.slopeQuotient a Real.sin_zero).comp meshSmall
  have c := (b.pow 2).const_mul (4*(2/361:ℝ)^2)
  rw [one_pow,mul_one] at c
  apply c.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [firstPower n s hn]
  simp only [Function.comp_apply,pitchStep,mesh,div_inv_eq_mul]
  ring

theorem stationTest (m : ℕ → ℕ) (r : ∀ n, n ≤ m n ∧ m n ≤ 2*n)
    (power : sustained (fun n => Complex.normSq (residue n (m n) false 0)))
    (flow : ∀ᶠ n in atTop, (max 0 (other n (76*n) (2*m n : ℕ)) - commonFlow n (2*m n)) /
      feedIn n < transfer n (2*m n)) :
    sustained (fun n => afterAt 76 n (m n)) ∧
    ∀ᶠ n in atTop, passes 76 n (2*m n) := by
  refine ⟨sufficient m r ((survivalTest m r false 0).mpr power),?_⟩
  filter_upwards [eventually_ge_atTop 2,nonzeroInput,flow] with n hn h g
  obtain ⟨l,u⟩ := r n
  exact (directionalPass n (2*m n) hn (by omega) (by omega) h).mpr g

end LightDeflection.Marker
